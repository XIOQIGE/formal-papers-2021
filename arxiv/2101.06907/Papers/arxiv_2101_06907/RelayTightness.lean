module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sissi Xiaoxiao Wu, Sherry Xue-Ying Ni,
   Jiaying Li, Anthony Man-Cho So, "Quartic Perturbation-based Outage-constrained Robust Design
   in Two-hop One-way Relay Networks", arXiv:2101.06907 (v1), https://arxiv.org/abs/2101.06907.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06907.MomentMethodM2
public import Papers.arxiv_2101_06907.MomentMethodM4
public import Papers.arxiv_2101_06907.TightnessAnalysis

/-!
# Relay-Network Tightness Bridge Between Problem (18) and Problem (20)

Specialization of Section V (`\label{sec:5}`, `\label{thm:2}`) to the two-hop relay network:
for any outage threshold `ρ ∈ (exp(-8), 9 / 20000)` (`0.00045`), every beamforming matrix `W`
satisfying the second-order moment safe approximation `IsM2Feasible net gamma rho W` (Problem
`(18)`) also satisfies the Bernstein safe approximation `IsB2Feasible net gamma rho W lam delta`
(Problem `(20)`), together with a concrete admissible two-relay complex-channel witness inhabiting
`IsM4Feasible`, `IsM2Feasible`, and `IsB2Feasible` simultaneously on `(exp(-8), 9 / 20000)`.

## Main declarations

* `Papers.«arxiv-2101.06907».integral_b2Quad_sq_eq`: exact identity between
  `‖U_2^{1/2} vec(W)‖_2^2` and `‖v_ξ‖_2^2 + 2 tr(R̄^2) + (tr R̄)^2` for Hermitian `W`.
* `Papers.«arxiv-2101.06907».IsM2Feasible.to_isB2Feasible`,
  `Papers.«arxiv-2101.06907».IsM2Feasible.exists_isB2Feasible`: Problem `(18)` feasibility implies
  Problem `(20)` feasibility on `ρ ∈ (exp(-8), 9 / 20000)`.
* `Papers.«arxiv-2101.06907».exists_admissible_m4_m2_b2_tightness_witness`: joint non-vacuity
  witness on `(exp(-8), 9 / 20000)` for an admissible two-relay complex-channel network.

## Source correspondence

* `Outage_Constrained_BF.tex` (`\label{sec:5}`, `\label{thm:2}`,
  `\label{main2_quad}`, `\label{main3}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06907

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

private def perturbIndexEquiv (L : ℕ) : Fin (4 * L) ≃ PerturbIdx L :=
  (Fintype.equivFinOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin]; ring)).symm

private def euclidCongrPerturb (L : ℕ) :
    EuclideanSpace ℝ (Fin (4 * L)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (PerturbIdx L) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun x ↦ WithLp.toLp 2 (fun u ↦ x ((perturbIndexEquiv L).symm u))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ WithLp.toLp 2 (fun i ↦ y (perturbIndexEquiv L i))
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun y ↦ by ext u; simp }
    (fun x ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      exact le_of_eq (Fintype.sum_equiv (perturbIndexEquiv L).symm _ _ fun _ ↦ rfl))
    (fun y ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      exact le_of_eq (Fintype.sum_equiv (perturbIndexEquiv L) _ _ fun _ ↦ rfl))

@[simp]
private lemma euclidCongrPerturb_apply {L : ℕ} (x : EuclideanSpace ℝ (Fin (4 * L)))
    (u : PerturbIdx L) :
    euclidCongrPerturb L x u = x ((perturbIndexEquiv L).symm u) := rfl

private lemma map_euclidCongrPerturb_stdGaussian (L : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin (4 * L)))).map (euclidCongrPerturb L) =
      stdGaussian (EuclideanSpace ℝ (PerturbIdx L)) := by
  let e := euclidCongrPerturb L
  let b : OrthonormalBasis (Fin (4 * L)) ℝ (EuclideanSpace ℝ (Fin (4 * L))) :=
    EuclideanSpace.basisFun (Fin (4 * L)) ℝ
  conv_rhs => rw [stdGaussian_eq_map_pi_orthonormalBasis (b.map e)]
  conv_lhs => rw [stdGaussian_eq_map_pi_orthonormalBasis b]
  rw [Measure.map_map e.continuous.measurable (by fun_prop)]
  congr 1; ext y; simp [map_sum, map_smul]

/-- For Hermitian `W`, the second-order moment variance `‖U_2^{1/2} vec(W)‖_2^2` equals
`‖v_ξ‖_2^2 + 2 tr(R̄^2) + (tr R̄)^2`. -/
theorem integral_b2Quad_sq_eq {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    {W : Matrix (Fin L) (Fin L) ℂ} (hW : W.IsHermitian) :
    ‖WithLp.toLp 2
        ((CFC.sqrt (U2Matrix net gamma)) *ᵥ (fun ij : Fin L × Fin L ↦ W ij.1 ij.2))‖ ^ 2 =
      ‖vXi net gamma W‖ ^ 2 +
        2 * (b2MatRBar net gamma W * b2MatRBar net gamma W).trace +
        (b2MatRBar net gamma W).trace ^ 2 := by
  let e := perturbIndexEquiv L
  let Ue := euclidCongrPerturb L
  let A : Matrix (PerturbIdx L) (PerturbIdx L) ℝ := -b2MatRBar net gamma W
  let a : EuclideanSpace ℝ (PerturbIdx L) := -vXi net gamma W
  let AFin : Matrix (Fin (4 * L)) (Fin (4 * L)) ℝ := A.submatrix e e
  let aFin : EuclideanSpace ℝ (Fin (4 * L)) := WithLp.toLp 2 (fun i ↦ a (e i))
  have hA : A.IsHermitian := (b2MatRBar_isHermitian net gamma W).neg
  have hAFin : AFin.IsHermitian := hA.submatrix e
  have hpt (p : (Fin L → ℂ) × (Fin L → ℂ)) :
      (⟪W, M2Matrix net gamma p.1 p.2⟫_ℂ).re =
        ⟪perturbToReal L p, A.toEuclideanLin (perturbToReal L p)⟫_ℝ +
          ⟪a, perturbToReal L p⟫_ℝ := by
    have h1 := fQuad_eq_m2 net gamma W p.1 p.2
    have h2 : fQuad net gamma W p.1 p.2 =
        -(sXi net gamma W + ⟪vXi net gamma W, perturbToReal L p⟫_ℝ +
          ⟪perturbToReal L p, (b2MatRBar net gamma W).toEuclideanLin (perturbToReal L p)⟫_ℝ) := by
      simpa only [Prod.mk.eta] using fQuad_eq_neg_b2Quad net gamma hW p.1 p.2
    rw [sXi_def] at h2
    simp only [A, a, map_neg, LinearMap.neg_apply, inner_neg_right, inner_neg_left]
    linarith
  have hgauss_eq (x : EuclideanSpace ℝ (Fin (4 * L))) :
      ⟪Ue x, A.toEuclideanLin (Ue x)⟫_ℝ + ⟪a, Ue x⟫_ℝ = gaussQuadLin AFin aFin x := by
    rw [gaussQuadLin_eq_sum, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    have hAU : (A.toEuclideanLin (Ue x)).ofLp = A *ᵥ (Ue x).ofLp := rfl
    rw [hAU]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, conj_trivial]
    have hlin : ∑ u : PerturbIdx L, (Ue x) u * a u = ∑ i : Fin (4 * L), x i * aFin i :=
      Fintype.sum_equiv e.symm _ _ fun u ↦ by simp [Ue, aFin, e]
    have hquad : (∑ u : PerturbIdx L, (∑ v : PerturbIdx L, A u v * (Ue x) v) * (Ue x) u) =
        ∑ i : Fin (4 * L), ∑ j : Fin (4 * L), x i * x j * AFin i j := by
      refine Fintype.sum_equiv e.symm _ _ fun u ↦ ?_
      rw [Finset.sum_mul]
      refine Fintype.sum_equiv e.symm _ _ fun v ↦ ?_
      simp only [Ue, euclidCongrPerturb_apply, AFin, Matrix.submatrix_apply, e,
        Equiv.apply_symm_apply]
      ring
    linarith
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (PerturbIdx L) ↦
      (⟪ξ, A.toEuclideanLin ξ⟫_ℝ + ⟪a, ξ⟫_ℝ) ^ 2) :=
    ((Continuous.inner continuous_id A.toEuclideanLin.toContinuousLinearMap.continuous).add
      (continuous_const.inner continuous_id)).pow 2
  have hint1 : ∫ p, ((⟪W, M2Matrix net gamma p.1 p.2⟫_ℂ).re) ^ 2 ∂channelPerturbMeasure L =
      ∫ ξ, (⟪ξ, A.toEuclideanLin ξ⟫_ℝ + ⟪a, ξ⟫_ℝ) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (PerturbIdx L)) := by
    rw [← map_perturbToReal_channelPerturbMeasure L,
      integral_map (perturbToReal L).continuous.aemeasurable hcont.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun p ↦ by dsimp only; rw [hpt p])
  have hint2 : ∫ ξ, (⟪ξ, A.toEuclideanLin ξ⟫_ℝ + ⟪a, ξ⟫_ℝ) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (PerturbIdx L)) =
      ∫ x, (gaussQuadLin AFin aFin x) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin (4 * L))) := by
    rw [← map_euclidCongrPerturb_stdGaussian L,
      integral_map Ue.continuous.aemeasurable hcont.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hgauss_eq x])
  have hanorm : ‖aFin‖ ^ 2 = ‖vXi net gamma W‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact Fintype.sum_equiv e _ _ fun i ↦ by simp [aFin, a]
  have htr2 : (AFin * AFin).trace = (b2MatRBar net gamma W * b2MatRBar net gamma W).trace := by
    rw [hAFin.trace_mul_self_eq_sum_sq,
      (b2MatRBar_isHermitian net gamma W).trace_mul_self_eq_sum_sq]
    exact Fintype.sum_equiv e _ _ fun i ↦ Fintype.sum_equiv e _ _ fun j ↦ by simp [AFin, A]
  have htr1 : AFin.trace ^ 2 = (b2MatRBar net gamma W).trace ^ 2 := by
    have ht : AFin.trace = -(b2MatRBar net gamma W).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, AFin, A, Matrix.submatrix_apply, Matrix.neg_apply,
        Finset.sum_neg_distrib]
      exact congrArg Neg.neg (Fintype.sum_equiv e _ _ fun _ ↦ rfl)
    rw [ht, neg_sq]
  rw [← integral_norm_sq_m2_eq net gamma hW, hint1, hint2, integral_gaussQuadLin_sq hAFin aFin,
    hanorm, htr2, htr1]

/-- **Relay-Network Relative Tightness (`IsM2Feasible → IsB2Feasible`)**:
for any `ρ ∈ (exp(-8), 9 / 20000)` (`0.00045`), every matrix `W` feasible for Problem `(18)`
(`IsM2Feasible`) is feasible for Problem `(20)` (`IsB2Feasible`) with canonical parameters
`λ = s^+(-R̄)` and `δ = √(tr(R̄^2) + ‖v_ξ‖^2 / 2)`. -/
theorem IsM2Feasible.to_isB2Feasible {L : ℕ} {net : RelayNetwork L} {gamma rho : ℝ}
    {W : Matrix (Fin L) (Fin L) ℂ}
    (hrho : rho ∈ Set.Ioo (Real.exp (-8)) (9 / 20000))
    (hfeas : IsM2Feasible net gamma rho W) :
    IsB2Feasible net gamma rho W
      (b2MatRBar_isHermitian net gamma W).neg.posPartMaxEigenvalue
      (Real.sqrt ((b2MatRBar net gamma W * b2MatRBar net gamma W).trace +
        ‖vXi net gamma W‖ ^ 2 / 2)) := by
  rcases hrho with ⟨hrho_gt, hrho_lt⟩
  rw [isM2Feasible_def] at hfeas
  rcases hfeas with ⟨hW, hsoc⟩
  have hrho0 : 0 < rho := (Real.exp_pos (-8)).trans hrho_gt
  let A : Matrix (PerturbIdx L) (PerturbIdx L) ℝ := -b2MatRBar net gamma W
  have hA : A.IsHermitian := (b2MatRBar_isHermitian net gamma W).neg
  set F : ℝ := Real.sqrt (b2MatRBar net gamma W * b2MatRBar net gamma W).trace
  have hF_nn : 0 ≤ (b2MatRBar net gamma W * b2MatRBar net gamma W).trace :=
    (b2MatRBar_isHermitian net gamma W).trace_mul_self_nonneg
  have hF_sq : F ^ 2 = (b2MatRBar net gamma W * b2MatRBar net gamma W).trace := Real.sq_sqrt hF_nn
  set V : ℝ := ‖vXi net gamma W‖
  set T : ℝ := -(b2MatRBar net gamma W).trace
  have hstep0 : (1 / Real.sqrt rho) * Real.sqrt (V ^ 2 + F ^ 2 + T ^ 2) ≤
      sXi net gamma W := by
    have hnorm_eq : ‖WithLp.toLp 2
        ((CFC.sqrt (U2Matrix net gamma)) *ᵥ (fun ij : Fin L × Fin L ↦ W ij.1 ij.2))‖ =
        Real.sqrt (V ^ 2 + 2 * F ^ 2 + T ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), integral_b2Quad_sq_eq net gamma hW.isHermitian, hF_sq]
      congr 1; dsimp [V, T]; ring
    rw [cRho_eq_inv_sqrt_of_gt hrho_gt, hnorm_eq, ← sXi_def] at hsoc
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg F]))
      (by positivity)).trans hsoc
  have hnorm1 : (V + F + |T|) / Real.sqrt 3 ≤ Real.sqrt (V ^ 2 + F ^ 2 + T ^ 2) := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num)), (Real.sqrt_mul (by positivity) 3).symm,
      ← Real.sqrt_sq (by positivity : 0 ≤ V + F + |T|), ← sq_abs T]
    exact Real.sqrt_le_sqrt
      (by nlinarith [sq_nonneg (V - F), sq_nonneg (F - |T|), sq_nonneg (|T| - V)])
  set delta0 : ℝ := Real.sqrt ((b2MatRBar net gamma W * b2MatRBar net gamma W).trace + V ^ 2 / 2)
  have hnorm2 : (1 / 4 : ℝ) * delta0 + (3 / 4 : ℝ) * F ≤ V + F := by
    have h1 : (1 / 4 : ℝ) * delta0 ≤ Real.sqrt ((1 / 16 : ℝ) * F ^ 2 + V ^ 2) := by
      have hd0 : delta0 = Real.sqrt (F ^ 2 + V ^ 2 / 2) := by rw [hF_sq]
      rw [hd0, show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
          rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg V])
    have h2 : Real.sqrt ((1 / 16 : ℝ) * F ^ 2 + V ^ 2) ≤ (1 / 4 : ℝ) * F + V := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 4 : ℝ) * F + V)]
      have hFV : 0 ≤ F * V := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have htr_term : T ≤ (1 / Real.sqrt (3 * rho)) * |T| := by
    have hone_le : 1 ≤ 1 / Real.sqrt (3 * rho) :=
      one_le_one_div (Real.sqrt_pos.mpr (by positivity))
        (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith))
    exact (le_abs_self _).trans
      ((one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right hone_le (abs_nonneg _)))
  have hsqrt_mul : Real.sqrt rho * Real.sqrt 3 = Real.sqrt (3 * rho) := by
    rw [← Real.sqrt_mul hrho0.le, mul_comm]
  have h3_div_sqrt3 : (3 : ℝ) / (4 * Real.sqrt (3 * rho)) = Real.sqrt 3 / (4 * Real.sqrt rho) := by
    rw [← hsqrt_mul, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination -4 * Real.sqrt rho * (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  set lam0 : ℝ := hA.posPartMaxEigenvalue
  have hlam_le_F : lam0 ≤ F := by
    simpa [A, F, neg_mul_neg] using hA.posPartMaxEigenvalue_le_frobenius
  have hsurr : T + (1 / (4 * Real.sqrt (3 * rho))) * delta0 +
      (Real.sqrt 3 / (4 * Real.sqrt rho)) * lam0 ≤ sXi net gamma W := by
    calc T + (1 / (4 * Real.sqrt (3 * rho))) * delta0 +
          (Real.sqrt 3 / (4 * Real.sqrt rho)) * lam0
        ≤ (1 / Real.sqrt (3 * rho)) * |T| + (1 / (4 * Real.sqrt (3 * rho))) * delta0 +
            ((3 : ℝ) / (4 * Real.sqrt (3 * rho))) * F := by
          rw [h3_div_sqrt3]
          exact add_le_add (add_le_add htr_term le_rfl)
            (mul_le_mul_of_nonneg_left hlam_le_F (by positivity))
      _ = (1 / Real.sqrt (3 * rho)) * (((1 / 4 : ℝ) * delta0 + (3 / 4 : ℝ) * F) + |T|) := by ring
      _ ≤ (1 / Real.sqrt (3 * rho)) * ((V + F) + |T|) :=
          mul_le_mul_of_nonneg_left (add_le_add hnorm2 le_rfl) (by positivity)
      _ = (1 / Real.sqrt rho) * ((V + F + |T|) / Real.sqrt 3) := by
          rw [← hsqrt_mul]
          field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne',
            (Real.sqrt_pos.mpr hrho0).ne']
      _ ≤ (1 / Real.sqrt rho) * Real.sqrt (V ^ 2 + F ^ 2 + T ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm1 (by positivity)
      _ ≤ sXi net gamma W := hstep0
  rw [isB2Feasible_iff]
  refine ⟨hW, hA.posPartMaxEigenvalue_nonneg, ?_, le_rfl, ?_⟩
  · simpa [A, sub_neg_eq_add] using hA.smul_one_sub_posSemidef_posPartMaxEigenvalue
  · have hterm1 : 2 * Real.sqrt (Real.log (1 / rho)) * delta0 ≤
        (1 / (4 * Real.sqrt (3 * rho))) * delta0 :=
      mul_le_mul_of_nonneg_right (two_mul_sqrt_log_inv_le hrho0 hrho_lt) (Real.sqrt_nonneg _)
    have hterm2 : -(2 * Real.log rho * lam0) ≤ (Real.sqrt 3 / (4 * Real.sqrt rho)) * lam0 := by
      rw [show -(2 * Real.log rho * lam0) = (2 * Real.log (1 / rho)) * lam0 by
        rw [one_div, Real.log_inv]; ring]
      exact mul_le_mul_of_nonneg_right (two_mul_log_inv_le hrho0 hrho_lt)
        hA.posPartMaxEigenvalue_nonneg
    have hT : T = -(b2MatRBar net gamma W).trace := rfl
    linarith

/-- Existential relay-level corollary of `\label{thm:2}`: on `(exp(-8), 9 / 20000)`, every
`IsM2Feasible` matrix `W` admits `(λ, δ)` satisfying `IsB2Feasible`. -/
theorem IsM2Feasible.exists_isB2Feasible {L : ℕ} {net : RelayNetwork L} {gamma rho : ℝ}
    {W : Matrix (Fin L) (Fin L) ℂ}
    (hrho : rho ∈ Set.Ioo (Real.exp (-8)) (9 / 20000))
    (hfeas : IsM2Feasible net gamma rho W) :
    ∃ lam delta : ℝ, IsB2Feasible net gamma rho W lam delta :=
  ⟨_, _, hfeas.to_isB2Feasible hrho⟩

/-- Joint intended-domain witness on `ρ = 11 / 25000 ∈ (exp(-8), 9 / 20000)` (`0.00044`):
an admissible two-relay network with non-real complex channels (`ε = η = 1 / 100`) and nonzero
`W = Matrix.diagonal ![10, 0]` simultaneously satisfies `IsM4Feasible`, `IsM2Feasible`, and
`IsB2Feasible`. -/
theorem exists_admissible_m4_m2_b2_tightness_witness :
    let rho : ℝ := 11 / 25000
    ∃ (net : RelayNetwork 2) (W : Matrix (Fin 2) (Fin 2) ℂ) (lam delta : ℝ),
      net.Admissible ∧ W ≠ 0 ∧ rho ∈ Set.Ioo (Real.exp (-8)) (9 / 20000) ∧
        IsM4Feasible net 1 rho W ∧ IsM2Feasible net 1 rho W ∧
        IsB2Feasible net 1 rho W lam delta := by
  dsimp only
  let net : RelayNetwork 2 :=
    ⟨2, ![1 + Complex.I, 2 - Complex.I], ![1 - Complex.I, 1 + 2 * Complex.I],
      1 / 100, 1 / 100, ![1 / 4, 1 / 4], 1 / 4⟩
  let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![10, 0]
  let vecW : Fin 2 × Fin 2 → ℂ := fun ij ↦ W ij.1 ij.2
  have hnet : net.Admissible := by
    rw [RelayNetwork.admissible_iff]
    refine ⟨by norm_num [net], by norm_num [net], by norm_num [net], fun ℓ ↦ ?_, by norm_num [net]⟩
    fin_cases ℓ <;> norm_num [net]
  have hrho : (11 / 25000 : ℝ) ∈ Set.Ioo (Real.exp (-8)) (9 / 20000) := by
    refine ⟨?_, by norm_num⟩
    have h7 : (7 : ℝ) ≤ Real.exp 2 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 5
      have heval : (∑ i ∈ Finset.range 5, (2 : ℝ) ^ i / (i.factorial : ℝ)) = 7 := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith
    have hexp8 : (25000 / 11 : ℝ) < Real.exp 8 := by
      have h2401 : (2401 : ℝ) ≤ Real.exp 8 := by
        rw [show (8 : ℝ) = ((4 : ℕ) : ℝ) * 2 by norm_num, Real.exp_nat_mul,
          show (2401 : ℝ) = 7 ^ 4 by norm_num]
        exact pow_le_pow_left₀ (by norm_num) h7 4
      linarith
    rw [Real.exp_neg]
    exact (inv_strictAnti₀ (by norm_num) hexp8).trans_eq (by norm_num)
  have hW_psd : W.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hnf : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; norm_num
  have hng : ‖(1 : ℂ) - Complex.I‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; norm_num
  have ha0 : a0Coeff net 1 W = 299 / 4 := by
    rw [a0Coeff_eq]
    simp only [Matrix.frobenius_inner_eq_sum_conj_mul, Fin.sum_univ_two, Fin.isValue, W,
      Matrix.diagonal_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      noiseLinkMatrix_apply, signalLinkMatrix_apply, actualChannelF_apply, actualChannelG_apply,
      Pi.zero_apply, mul_zero, add_zero, net, Matrix.cons_val_zero, hng, RCLike.star_def]
    norm_num [Complex.ext_iff]
  have hc_le : cRho (11 / 25000) ≤ 48 := by
    rw [cRho_eq_inv_sqrt_of_gt hrho.1, one_div,
      inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr (by norm_num))]
    rw [show (48 : ℝ) = Real.sqrt (48 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num), ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hm4 : IsM4Feasible net 1 (11 / 25000) W := by
    have hvec : star vecW ⬝ᵥ (U4Matrix net 1 *ᵥ vecW) =
        (100 : ℂ) * U4Matrix net 1 (0, 0) (0, 0) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
        vecW, W, Matrix.diagonal_apply, Pi.star_apply, ↓reduceIte]
      norm_num; ring
    have hquad : (star vecW ⬝ᵥ (U4Matrix net 1 *ᵥ vecW)).re ≤ 2 := by
      rw [hvec, U4Matrix_apply]
      simp_rw [m4CoeffC_eq]
      simp only [↓reduceIte, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, net,
        Matrix.cons_val_zero, hnf, hng, Complex.star_def, map_sub, map_add, map_mul, map_one]
      norm_num [Complex.ext_iff, map_div₀, map_ofNat]
    have hnorm_le : ‖WithLp.toLp 2 ((CFC.sqrt (U4Matrix net 1)) *ᵥ vecW)‖ ≤ 3 / 2 := by
      have hsq : ‖WithLp.toLp 2 ((CFC.sqrt (U4Matrix net 1)) *ᵥ vecW)‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
        rw [cfcSqrt_norm_sq_eq_re_quad (U4Matrix_posSemidef net 1) vecW]; linarith
      exact (abs_le.mp ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by norm_num)))).2
    rw [isM4Feasible_def]
    refine ⟨hW_psd, ?_⟩
    rw [ha0]
    nlinarith [cRho_pos (by norm_num : (0 : ℝ) < 11 / 25000),
      norm_nonneg (WithLp.toLp 2 ((CFC.sqrt (U4Matrix net 1)) *ᵥ vecW))]
  have hm2 : IsM2Feasible net 1 (11 / 25000) W := by
    have hvec : star vecW ⬝ᵥ (U2Matrix net 1 *ᵥ vecW) =
        (100 : ℂ) * U2Matrix net 1 (0, 0) (0, 0) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
        vecW, W, Matrix.diagonal_apply, Pi.star_apply, ↓reduceIte]
      norm_num; ring
    have hquad : (star vecW ⬝ᵥ (U2Matrix net 1 *ᵥ vecW)).re ≤ 2 := by
      rw [hvec, U2Matrix_diag_apply]
      simp_rw [m2CoeffC_eq]
      simp only [↓reduceIte, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, net,
        Matrix.cons_val_zero, hnf, hng, Complex.star_def, map_sub, map_add, map_mul]
      norm_num [Complex.ext_iff, map_div₀, map_ofNat]
    have hnorm_le : ‖WithLp.toLp 2 ((CFC.sqrt (U2Matrix net 1)) *ᵥ vecW)‖ ≤ 3 / 2 := by
      have hsq : ‖WithLp.toLp 2 ((CFC.sqrt (U2Matrix net 1)) *ᵥ vecW)‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
        rw [cfcSqrt_norm_sq_eq_re_quad (U2Matrix_posSemidef net 1) vecW]; linarith
      exact (abs_le.mp ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by norm_num)))).2
    rw [isM2Feasible_def]
    refine ⟨hW_psd, ?_⟩
    rw [ha0]
    nlinarith [cRho_pos (by norm_num : (0 : ℝ) < 11 / 25000),
      norm_nonneg (WithLp.toLp 2 ((CFC.sqrt (U2Matrix net 1)) *ᵥ vecW))]
  exact ⟨net, W, _, _, hnet,
    fun h ↦ by simpa [W] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h,
    hrho, hm4, hm2, hm2.to_isB2Feasible hrho⟩

end Papers.arxiv_2101_06907

end
