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

public import PaperLib.Probability.Malliavin.IsonormalChaos.PolynomialHypercontractivity
public import Papers.arxiv_2101_06907.GaussianRealification
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Quartic Gaussian Moment Inequality and SOC Safe Approximation

Quartic hypercontractivity calibration `(13)`–`(14)`, affine quartic chaos model and PSD quadratic
representation (`\label{thm:1}` part (a)), Janson quartic moment bound (`\label{thm:mom-bd}`),
second-order cone safe tractable approximation (`\label{thm:1}` part (b) and `\label{appendix:1}`),
and the complex-Gaussian matrix-inner moment safe approximation underlying `(16)` and `(18)` for
`arXiv:2101.06907v1`.

## Main declarations

* Calibration (`(13)`–`(14)`): `Papers.«arxiv-2101.06907».qRho`, `Papers.«arxiv-2101.06907».cRho`,
  `Papers.«arxiv-2101.06907».qRho_ge_two`, `Papers.«arxiv-2101.06907».two_lt_qRho_of_le`,
  `Papers.«arxiv-2101.06907».qRho_eq_two_of_gt`, `Papers.«arxiv-2101.06907».cRho_pos`,
  `Papers.«arxiv-2101.06907».cRho_eq_inv_sqrt_of_gt`,
  `Papers.«arxiv-2101.06907».qRho_hypercontractivity_bound`.
* Chaos model & Theorem 1 / Lemma 1: `Papers.«arxiv-2101.06907».ChaosTermIdx`,
  `Papers.«arxiv-2101.06907».chaosMonomial`, `Papers.«arxiv-2101.06907».QuarticChaosModel`,
  `Papers.«arxiv-2101.06907».QuarticChaosModel.vVec`,
  `Papers.«arxiv-2101.06907».QuarticChaosModel.fBarComplex`,
  `Papers.«arxiv-2101.06907».QuarticChaosModel.fComplex`,
  `Papers.«arxiv-2101.06907».QuarticChaosModel.UInst`,
  `Papers.«arxiv-2101.06907».QuarticChaosModel.UMean`, `Papers.«arxiv-2101.06907».thm1_part_a`,
  `Papers.«arxiv-2101.06907».quartic_chaos_moment_bound`,
  `Papers.«arxiv-2101.06907».thm1_part_b_repaired`,
  `Papers.«arxiv-2101.06907».thm1_soc_safe_repaired`.
* Matrix-inner SOC safe approximation: `Papers.«arxiv-2101.06907».matrixMomCov`,
  `Papers.«arxiv-2101.06907».matrixInner_moment_soc_safe`,
  `Papers.«arxiv-2101.06907».exists_matrixInner_moment_soc_safe_witness`.

## Source correspondence

* `Outage_Constrained_BF.tex` (`\label{thm:1}`,
  `\label{chance_Q}`, `\label{c(epsilon)}`, `\label{q(epsilon)}`, `\label{SOC constrain}`,
  `\label{main2}`, `\label{main2_quad}`, `\label{appendix:1}`, `\label{thm:mom-bd}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06907

open MeasureTheory MvPolynomial ProbabilityTheory Real
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder
open scoped Matrix.Norms.Frobenius NNReal

/-! ### Moment exponent `q(ρ)` and SOC scale factor `c(ρ)` (`(13)`–`(14)`) -/

/-- Moment order `q(ρ)` (`\label{q(epsilon)}`, Eq. `(14)`):
`(-ln ρ + √((ln ρ)^2 - 8 ln ρ)) / 4` when `ρ ∈ (0, exp(-8)]`, and `2` otherwise. -/
def qRho (rho : ℝ) : ℝ :=
  if 0 < rho ∧ rho ≤ Real.exp (-8) then
    (-Real.log rho + Real.sqrt (Real.log rho ^ 2 - 8 * Real.log rho)) / 4
  else 2

@[simp] theorem qRho_def (rho : ℝ) :
    qRho rho = if 0 < rho ∧ rho ≤ Real.exp (-8) then
      (-Real.log rho + Real.sqrt (Real.log rho ^ 2 - 8 * Real.log rho)) / 4 else 2 := by rfl

/-- Safe SOC scale factor `c(ρ)` (`\label{c(epsilon)}`, Eq. `(13)`):
`(q(ρ) - 1)^2 exp(2 q(ρ) / (q(ρ) - 1))` if `q(ρ) > 2`, and `1 / √ρ` otherwise. -/
def cRho (rho : ℝ) : ℝ :=
  if 2 < qRho rho then (qRho rho - 1) ^ 2 * Real.exp (2 * qRho rho / (qRho rho - 1))
  else 1 / Real.sqrt rho

@[simp] theorem cRho_def (rho : ℝ) :
    cRho rho = if 2 < qRho rho then
      (qRho rho - 1) ^ 2 * Real.exp (2 * qRho rho / (qRho rho - 1)) else 1 / Real.sqrt rho := by
  rfl

/-- For `0 < ρ ≤ exp(-8)`, `2 < qRho ρ` (`qRho(exp(-8)) = 2 + 2√2 > 2`). -/
theorem two_lt_qRho_of_le {rho : ℝ} (hrho0 : 0 < rho) (hrho8 : rho ≤ Real.exp (-8)) :
    2 < qRho rho := by
  rw [qRho_def, ite_eq_left_of_eq_true _ _ (eq_true ⟨hrho0, hrho8⟩)]
  have hlog : Real.log rho ≤ -8 := (Real.log_le_log hrho0 hrho8).trans_eq (Real.log_exp (-8))
  linarith [Real.sqrt_pos.mpr (by nlinarith : 0 < Real.log rho ^ 2 - 8 * Real.log rho)]

/-- For every `ρ : ℝ`, `2 ≤ qRho ρ`. -/
theorem qRho_ge_two (rho : ℝ) : 2 ≤ qRho rho := by
  by_cases h : 0 < rho ∧ rho ≤ Real.exp (-8)
  · exact (two_lt_qRho_of_le h.1 h.2).le
  · rw [qRho_def, ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- Whenever `exp(-8) < ρ`, `qRho ρ = 2`. -/
theorem qRho_eq_two_of_gt {rho : ℝ} (hrho : Real.exp (-8) < rho) : qRho rho = 2 :=
  (qRho_def rho).trans
    (ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ not_lt_of_ge h.2 hrho))

/-- Whenever `exp(-8) < ρ`, `cRho ρ = 1 / √ρ`. -/
theorem cRho_eq_inv_sqrt_of_gt {rho : ℝ} (hrho : Real.exp (-8) < rho) :
    cRho rho = 1 / Real.sqrt rho := by
  rw [cRho_def, qRho_eq_two_of_gt hrho, ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl 2))]

/-- Strict positivity of `cRho ρ` for every `ρ > 0`. -/
theorem cRho_pos {rho : ℝ} (hrho : 0 < rho) : 0 < cRho rho := by
  rw [cRho_def]; split_ifs with hq
  · have hq1 : 0 < qRho rho - 1 := by linarith
    positivity
  · exact one_div_pos.mpr (Real.sqrt_pos.mpr hrho)

/-- Core calibration bound for `(q(ρ), c(ρ))`: for every `ρ > 0`,
`((q(ρ) - 1)^2 / c(ρ)) ^ q(ρ) ≤ ρ`. -/
theorem qRho_hypercontractivity_bound {rho : ℝ} (hrho : 0 < rho) :
    ((qRho rho - 1) ^ 2 / cRho rho) ^ qRho rho ≤ rho := by
  by_cases hle : rho ≤ Real.exp (-8)
  · have hq2 : 2 < qRho rho := two_lt_qRho_of_le hrho hle
    have hq1 : 0 < qRho rho - 1 := by linarith
    have hc : cRho rho = (qRho rho - 1) ^ 2 * Real.exp (2 * qRho rho / (qRho rho - 1)) := by
      rw [cRho_def, ite_eq_left_of_eq_true _ _ (eq_true hq2)]
    have hlog : Real.log rho ≤ -8 := (Real.log_le_log hrho hle).trans_eq (Real.log_exp (-8))
    have hq_eq : qRho rho =
        (-Real.log rho + Real.sqrt (Real.log rho ^ 2 - 8 * Real.log rho)) / 4 := by
      rw [qRho_def, ite_eq_left_of_eq_true _ _ (eq_true ⟨hrho, hle⟩)]
    have hquad_le : (-Real.log rho) * (qRho rho - 1) ≤ 2 * (qRho rho) ^ 2 := by
      have h4 : 4 * qRho rho + Real.log rho = Real.sqrt (Real.log rho ^ 2 - 8 * Real.log rho) := by
        rw [hq_eq]; ring
      have hsq1 : (4 * qRho rho + Real.log rho) ^ 2 = Real.log rho ^ 2 - 8 * Real.log rho := by
        rw [h4, Real.sq_sqrt (by nlinarith)]
      nlinarith [hsq1]
    have hdiv : (qRho rho - 1) ^ 2 / cRho rho = Real.exp (-2 * qRho rho / (qRho rho - 1)) := by
      rw [hc, div_mul_eq_div_div, div_self (pow_ne_zero 2 hq1.ne'), one_div, ← Real.exp_neg]
      congr 1; ring
    rw [hdiv, ← Real.exp_mul]
    conv_rhs => rw [← Real.exp_log hrho]
    rw [Real.exp_le_exp, div_mul_eq_mul_div, div_le_iff₀ hq1]
    linarith
  · have hgt : Real.exp (-8) < rho := lt_of_not_ge hle
    rw [qRho_eq_two_of_gt hgt, cRho_eq_inv_sqrt_of_gt hgt,
      show ((2 : ℝ) - 1) ^ 2 / (1 / Real.sqrt rho) = Real.sqrt rho by
        rw [show ((2 : ℝ) - 1) ^ 2 = 1 by norm_num, one_div_one_div],
      Real.rpow_two, Real.sq_sqrt hrho.le]

/-! ### Quartic chaos index set, monomials, and affine chaos model -/

/-- Index set `S` of degree-`≤ 4` chaos terms over `Fin m`:
constant slot `Unit`, linear `Fin m`, quadratic `Fin m × Fin m`, cubic `Fin m × Fin m × Fin m`,
and quartic `Fin m × Fin m × Fin m × Fin m` (`\label{thm:1}` part (a)). -/
abbrev ChaosTermIdx (m : ℕ) : Type :=
  Unit ⊕ Fin m ⊕ (Fin m × Fin m) ⊕ (Fin m × Fin m × Fin m) ⊕ (Fin m × Fin m × Fin m × Fin m)

instance instDecidableEqChaosTermIdx (m : ℕ) : DecidableEq (ChaosTermIdx m) :=
  have : DecidableEq (Fin m × Fin m × Fin m) := inferInstance
  have : DecidableEq (Fin m × Fin m × Fin m × Fin m) := inferInstance
  inferInstance

/-- Real monomial vector indexed by `ChaosTermIdx m` (`0` at `Unit`, and coordinate products
`ξ_i`, `ξ_{j₁} ξ_{j₂}`, `ξ_{k₁} ξ_{k₂} ξ_{k₃}`, `ξ_{ℓ₁} ξ_{ℓ₂} ξ_{ℓ₃} ξ_{ℓ₄}` on degree `1..4`). -/
def chaosMonomial {m : ℕ} (ξ : Fin m → ℝ) : ChaosTermIdx m → ℝ
  | Sum.inl () => 0
  | Sum.inr (Sum.inl i) => ξ i
  | Sum.inr (Sum.inr (Sum.inl j)) => ξ j.1 * ξ j.2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => ξ k.1 * ξ k.2.1 * ξ k.2.2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr l))) => ξ l.1 * ξ l.2.1 * ξ l.2.2.1 * ξ l.2.2.2

@[simp] theorem chaosMonomial_zero {m : ℕ} (ξ : Fin m → ℝ) : chaosMonomial ξ (Sum.inl ()) = 0 := by
  rfl
@[simp] theorem chaosMonomial_deg1 {m : ℕ} (ξ : Fin m → ℝ) (i : Fin m) :
    chaosMonomial ξ (Sum.inr (Sum.inl i)) = ξ i := by rfl
@[simp] theorem chaosMonomial_deg2 {m : ℕ} (ξ : Fin m → ℝ) (j : Fin m × Fin m) :
    chaosMonomial ξ (Sum.inr (Sum.inr (Sum.inl j))) = ξ j.1 * ξ j.2 := by rfl
@[simp] theorem chaosMonomial_deg3 {m : ℕ} (ξ : Fin m → ℝ) (k : Fin m × Fin m × Fin m) :
    chaosMonomial ξ (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) = ξ k.1 * ξ k.2.1 * ξ k.2.2 := by rfl
@[simp] theorem chaosMonomial_deg4 {m : ℕ} (ξ : Fin m → ℝ) (l : Fin m × Fin m × Fin m × Fin m) :
    chaosMonomial ξ (Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))) =
      ξ l.1 * ξ l.2.1 * ξ l.2.2.1 * ξ l.2.2.2 := by rfl

private def chaosMvMonomial {m : ℕ} : ChaosTermIdx m → MvPolynomial (Fin m) ℝ
  | Sum.inl () => 0
  | Sum.inr (Sum.inl i) => MvPolynomial.X i
  | Sum.inr (Sum.inr (Sum.inl j)) => MvPolynomial.X j.1 * MvPolynomial.X j.2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) =>
      MvPolynomial.X k.1 * MvPolynomial.X k.2.1 * MvPolynomial.X k.2.2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr l))) =>
      MvPolynomial.X l.1 * MvPolynomial.X l.2.1 * MvPolynomial.X l.2.2.1 * MvPolynomial.X l.2.2.2

private lemma eval_chaosMvMonomial {m : ℕ} (ξ : Fin m → ℝ) (s : ChaosTermIdx m) :
    MvPolynomial.eval ξ (chaosMvMonomial s) = chaosMonomial ξ s := by
  rcases s with ⟨⟩ | i | j | k | l <;> simp [chaosMvMonomial, chaosMonomial]

private lemma totalDegree_chaosMvMonomial_le {m : ℕ} (s : ChaosTermIdx m) :
    (chaosMvMonomial s).totalDegree ≤ 4 := by
  have hX (i : Fin m) : (MvPolynomial.X i : MvPolynomial (Fin m) ℝ).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_X (R := ℝ) i).le
  rcases s with ⟨⟩ | i | j | k | l
  · simp [chaosMvMonomial]
  · exact (hX i).trans (by omega)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by linarith [hX j.1, hX j.2])
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by
      linarith [MvPolynomial.totalDegree_mul
        (MvPolynomial.X k.1 : MvPolynomial (Fin m) ℝ) (MvPolynomial.X k.2.1),
        hX k.1, hX k.2.1, hX k.2.2])
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by
      linarith [MvPolynomial.totalDegree_mul
        (MvPolynomial.X l.1 * MvPolynomial.X l.2.1 : MvPolynomial (Fin m) ℝ)
        (MvPolynomial.X l.2.2.1),
        MvPolynomial.totalDegree_mul
          (MvPolynomial.X l.1 : MvPolynomial (Fin m) ℝ) (MvPolynomial.X l.2.1),
        hX l.1, hX l.2.1, hX l.2.2.1, hX l.2.2.2])

private lemma totalDegree_sum_le_four {σ α : Type*} (S : Finset α) (f : α → MvPolynomial σ ℝ)
    (hf : ∀ a ∈ S, (f a).totalDegree ≤ 4) : (∑ a ∈ S, f a).totalDegree ≤ 4 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self a S))
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)))

private lemma continuous_eval_mvPoly {σ : Type*} (P : MvPolynomial σ ℝ) :
    Continuous (fun x : σ → ℝ ↦ MvPolynomial.eval x P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial s r =>
    have hfn : (fun x : σ → ℝ ↦ MvPolynomial.eval x (MvPolynomial.monomial s r)) =
        fun x : σ → ℝ ↦ r * ∏ i ∈ s.support, (x i) ^ (s i) := by
      ext x; simp [MvPolynomial.eval_monomial, Finsupp.prod]
    rw [hfn]; fun_prop
  | add P Q hP hQ =>
    have hfn : (fun x : σ → ℝ ↦ MvPolynomial.eval x (P + Q)) =
        fun x : σ → ℝ ↦ MvPolynomial.eval x P + MvPolynomial.eval x Q := by
      ext x; simp [map_add]
    rw [hfn]; exact Continuous.add hP hQ

private lemma integrable_eval_mvPoly_pi {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℝ) :
    Integrable (fun x : σ → ℝ ↦ MvPolynomial.eval x P)
      (Measure.pi fun _ : σ ↦ (gaussianReal 0 1 : Measure ℝ)) := by
  have hrew : (fun x : σ → ℝ ↦ MvPolynomial.eval x P) =
      fun x : σ → ℝ ↦ ∑ s ∈ P.support, P.coeff s * ∏ i : σ, (x i) ^ (s i) := by
    ext x; conv_lhs => rw [P.as_sum]
    simp only [map_sum, MvPolynomial.eval_monomial, Finsupp.prod]
    refine Finset.sum_congr rfl fun s _ ↦ congrArg _ (Finset.prod_subset
      (Finset.subset_univ s.support) fun i _ hi ↦ ?_)
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  rw [hrew]
  exact integrable_finsetSum P.support fun s _ ↦
    (Integrable.fintype_prod (f := fun (i : σ) (y : ℝ) ↦ y ^ (s i)) fun _ ↦
      TauCeti.integrable_pow_gaussianReal 0 1 _).const_mul (P.coeff s)

private lemma integrable_eval_mvPoly_stdGaussian {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) :
    Integrable (fun x : EuclideanSpace ℝ σ ↦ MvPolynomial.eval x.ofLp P)
      (stdGaussian (EuclideanSpace ℝ σ)) := by
  rw [← map_pi_eq_stdGaussian (ι := σ)]
  exact (integrable_map_measure
    ((continuous_eval_mvPoly P).comp (EuclideanSpace.equiv σ ℝ).continuous).aestronglyMeasurable
    (WithLp.measurable_toLp 2 (σ → ℝ)).aemeasurable).mpr (integrable_eval_mvPoly_pi P)

/-- Affine quartic Gaussian polynomial family `f(x, ξ)` on `(Fin n → ℂ) × (Fin m → ℝ)`
(`\label{thm:1}`): affine nominal offset `a0` and `ℝ`-affine coefficient maps `aS s` for each
index `s : ChaosTermIdx m`. -/
@[ext]
structure QuarticChaosModel (n m : ℕ) where
  /-- Affine nominal offset `a_0 : ℂ^n →ᵃ[ℝ] ℂ`. -/
  a0 : (Fin n → ℂ) →ᵃ[ℝ] ℂ
  /-- Affine chaos coefficients `a_s : ℂ^n →ᵃ[ℝ] ℂ` indexed by `s ∈ ChaosTermIdx m`. -/
  aS : ChaosTermIdx m → ((Fin n → ℂ) →ᵃ[ℝ] ℂ)

/-- Bundled `ℝ`-affine map `x ↦ v(x)` (`v(x)_s = a_s(x)`). -/
def QuarticChaosModel.vVecAffine {n m : ℕ} (model : QuarticChaosModel n m) :
    (Fin n → ℂ) →ᵃ[ℝ] EuclideanSpace ℂ (ChaosTermIdx m) :=
  (WithLp.linearEquiv 2 ℝ (ChaosTermIdx m → ℂ)).symm.toAffineMap.comp
    (AffineMap.pi (fun s ↦ model.aS s))

/-- Coefficient vector `v(x) ∈ EuclideanSpace ℂ (ChaosTermIdx m)` (`\label{thm:1}` part (a)). -/
def QuarticChaosModel.vVec {n m : ℕ} (model : QuarticChaosModel n m) (x : Fin n → ℂ) :
    EuclideanSpace ℂ (ChaosTermIdx m) :=
  model.vVecAffine x

@[simp] theorem QuarticChaosModel.vVec_apply {n m : ℕ} (model : QuarticChaosModel n m)
    (x : Fin n → ℂ) (s : ChaosTermIdx m) : model.vVec x s = model.aS s x := by rfl

/-- Perturbation part `f̄(x, ξ) = ∑_{s ∈ S} ξ_s a_s(x)` (`\label{thm:1}` part (a)). -/
def QuarticChaosModel.fBarComplex {n m : ℕ} (model : QuarticChaosModel n m)
    (x : Fin n → ℂ) (ξ : Fin m → ℝ) : ℂ :=
  ∑ s : ChaosTermIdx m, (chaosMonomial ξ s : ℂ) * model.aS s x

@[simp] theorem QuarticChaosModel.fBarComplex_def {n m : ℕ} (model : QuarticChaosModel n m)
    (x : Fin n → ℂ) (ξ : Fin m → ℝ) :
    model.fBarComplex x ξ = ∑ s : ChaosTermIdx m, (chaosMonomial ξ s : ℂ) * model.aS s x := by rfl

/-- Full quartic function `f(x, ξ) = -a_0(x) + f̄(x, ξ)` (`\label{thm:1}`). -/
def QuarticChaosModel.fComplex {n m : ℕ} (model : QuarticChaosModel n m)
    (x : Fin n → ℂ) (ξ : Fin m → ℝ) : ℂ :=
  -model.a0 x + model.fBarComplex x ξ

@[simp] theorem QuarticChaosModel.fComplex_def {n m : ℕ} (model : QuarticChaosModel n m)
    (x : Fin n → ℂ) (ξ : Fin m → ℝ) :
    model.fComplex x ξ = -model.a0 x + model.fBarComplex x ξ := by rfl

theorem QuarticChaosModel.fComplex_add_a0 {n m : ℕ} (model : QuarticChaosModel n m)
    (x : Fin n → ℂ) (ξ : Fin m → ℝ) :
    model.fComplex x ξ + model.a0 x = model.fBarComplex x ξ := by rw [fComplex_def]; ring

/-- Instantaneous rank-one PSD matrix `U(ξ) = m(ξ) m(ξ)^H` (`\label{thm:1}` part (a)). -/
def QuarticChaosModel.UInst {n m : ℕ} (_model : QuarticChaosModel n m) (ξ : Fin m → ℝ) :
    Matrix (ChaosTermIdx m) (ChaosTermIdx m) ℂ :=
  Matrix.vecMulVec (fun s ↦ (chaosMonomial ξ s : ℂ)) (star fun s ↦ (chaosMonomial ξ s : ℂ))

@[simp] theorem QuarticChaosModel.UInst_apply {n m : ℕ} (model : QuarticChaosModel n m)
    (ξ : Fin m → ℝ) (s t : ChaosTermIdx m) :
    model.UInst ξ s t = (chaosMonomial ξ s : ℂ) * (chaosMonomial ξ t : ℂ) := by
  simp [QuarticChaosModel.UInst, Matrix.vecMulVec_apply]

/-- Expected moment matrix `U = 𝔼[U(ξ)]` under `ξ ~ N(0, I_m)` (`\label{thm:1}` part (b)). -/
def QuarticChaosModel.UMean {n m : ℕ} (model : QuarticChaosModel n m) :
    Matrix (ChaosTermIdx m) (ChaosTermIdx m) ℂ :=
  Matrix.of fun s t ↦
    ∫ ξ : EuclideanSpace ℝ (Fin m), model.UInst ξ.ofLp s t ∂stdGaussian (EuclideanSpace ℝ (Fin m))

@[simp] theorem QuarticChaosModel.UMean_apply {n m : ℕ} (model : QuarticChaosModel n m)
    (s t : ChaosTermIdx m) :
    model.UMean s t = ∫ ξ : EuclideanSpace ℝ (Fin m), model.UInst ξ.ofLp s t
      ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := by rfl

/-! ### General second-moment PSD and `CFC.sqrt` norm helpers -/

private lemma quadratic_vecMulVec_eq_norm_sq {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    star v ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ v) = ((‖star v ⬝ᵥ u‖ ^ 2 : ℝ) : ℂ) := by
  set z : ℂ := star v ⬝ᵥ u
  have hz : star v ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ v) = z * star z := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul, star_sum, star_mul, star_star, z]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hz, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma cfcSqrt_norm_sq_eq_re_quad_gen {ι : Type*} [Fintype ι]
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℂ) IsSelfAdjoint]
    {U : Matrix ι ι ℂ} (hU : U.PosSemidef) (v : ι → ℂ) :
    ‖WithLp.toLp 2 ((CFC.sqrt U) *ᵥ v)‖ ^ 2 =
      (star v ⬝ᵥ (U *ᵥ v)).re := by
  classical
  have hsq : CFC.sqrt U * CFC.sqrt U = U := CFC.sqrt_mul_sqrt_self U hU.nonneg
  have hh : (CFC.sqrt U)ᴴ = CFC.sqrt U :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg U)).isHermitian.eq
  let y : EuclideanSpace ℂ ι := WithLp.toLp 2 ((CFC.sqrt U) *ᵥ v)
  have hnorm : ((‖y‖ ^ 2 : ℝ) : ℂ) = star y.ofLp ⬝ᵥ y.ofLp := by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) y
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    simpa [RCLike.ofReal_eq_complex_ofReal] using h1.symm
  have hquad : star y.ofLp ⬝ᵥ y.ofLp = star v ⬝ᵥ (U *ᵥ v) := by
    dsimp [y]
    rw [Matrix.star_mulVec, hh, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hsq,
      ← Matrix.dotProduct_mulVec]
  exact congrArg Complex.re (hnorm.trans hquad)

/-- Squared Euclidean norm of `U^{1/2} v` equals `Re(v^H U v)` for positive semidefinite `U`. -/
theorem cfcSqrt_norm_sq_eq_re_quad {L : ℕ}
    {U : Matrix (Fin L × Fin L) (Fin L × Fin L) ℂ} (hU : U.PosSemidef)
    (v : Fin L × Fin L → ℂ) :
    ‖WithLp.toLp 2 ((CFC.sqrt U) *ᵥ v)‖ ^ 2 =
      (star v ⬝ᵥ (U *ᵥ v)).re :=
  cfcSqrt_norm_sq_eq_re_quad_gen hU v

private lemma posSemidef_and_second_moment_of_entrywise {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℂ) IsSelfAdjoint]
    {μ : Measure Ω} (u : Ω → ι → ℂ)
    (hint : ∀ i j : ι, Integrable (fun ω ↦ u ω i * star (u ω j)) μ) :
    let U : Matrix ι ι ℂ := Matrix.of fun i j ↦ ∫ ω, u ω i * star (u ω j) ∂μ
    U.PosSemidef ∧ ∀ v : ι → ℂ,
      ∫ ω, ‖star v ⬝ᵥ u ω‖ ^ 2 ∂μ =
        ‖WithLp.toLp 2 ((CFC.sqrt U) *ᵥ v)‖ ^ 2 := by
  classical
  intro U
  have hquad_int (v : ι → ℂ) :
      ∫ ω, star v ⬝ᵥ (Matrix.vecMulVec (u ω) (star (u ω)) *ᵥ v) ∂μ = star v ⬝ᵥ (U *ᵥ v) := by
    have hpt : (fun ω ↦ star v ⬝ᵥ (Matrix.vecMulVec (u ω) (star (u ω)) *ᵥ v)) =
        fun ω ↦ ∑ i : ι, ∑ j : ι, (star (v i) * v j) * (u ω i * star (u ω j)) := by
      ext ω
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpt, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul _]
    simp only [dotProduct, Matrix.mulVec, U, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; ring
  have hpsd : U.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · ext i j
      simp only [U, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def]
      rw [← integral_conj]
      exact integral_congr_ae (.of_forall fun _ ↦ by simp [mul_comm])
    · rw [← hquad_int v]
      simp_rw [quadratic_vecMulVec_eq_norm_sq, ← RCLike.ofReal_eq_complex_ofReal]
      rw [_root_.integral_ofReal]
      exact RCLike.ofReal_nonneg.mpr (integral_nonneg fun _ ↦ sq_nonneg _)
  refine ⟨hpsd, fun v ↦ ?_⟩
  rw [cfcSqrt_norm_sq_eq_re_quad_gen hpsd v, ← hquad_int v]
  simp_rw [quadratic_vecMulVec_eq_norm_sq, ← RCLike.ofReal_eq_complex_ofReal]
  rw [_root_.integral_ofReal]; simp

private lemma markov_rpow_prob_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ} {q t : ℝ} (hq : 2 ≤ q) (ht : 0 < t)
    (hg_int : Integrable (fun ω ↦ |g ω| ^ q) μ) :
    μ.real {ω | t ≤ |g ω|} ≤ (∫ ω, |g ω| ^ q ∂μ) / t ^ q := by
  have hq0 : 0 < q := by linarith
  have hset : {ω | t ≤ |g ω|} = {ω | t ^ q ≤ |g ω| ^ q} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ Real.rpow_le_rpow ht.le h hq0.le, fun h ↦ by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg ht.le q) h (one_div_nonneg.mpr hq0.le)
      rwa [← Real.rpow_mul ht.le, ← Real.rpow_mul (abs_nonneg _),
        mul_one_div_cancel hq0.ne', Real.rpow_one, Real.rpow_one] at h1⟩
  rw [hset, le_div_iff₀' (Real.rpow_pos_of_pos ht q)]
  exact mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
    hg_int (t ^ q)

/-! ### Theorem 1(a), Lemma 1, and Theorem 1(b) -/

/-- **Theorem 1(a)** (`\label{thm:1}`): `U(ξ)` is Hermitian positive semidefinite, `vVec` comes
from the `ℝ`-affine map `vVecAffine`, and whenever `Im f̄(x, ξ) = 0`,
`(Re f̄(x, ξ))^2 = Re (v(x)^H U(ξ) v(x))`. -/
theorem thm1_part_a {n m : ℕ} (model : QuarticChaosModel n m) (ξ : Fin m → ℝ) :
    (model.UInst ξ).PosSemidef ∧
      (∀ x : Fin n → ℂ, model.vVec x = model.vVecAffine x) ∧
      ∀ x : Fin n → ℂ, (model.fBarComplex x ξ).im = 0 →
        (model.fBarComplex x ξ).re ^ 2 =
          (star (model.vVec x).ofLp ⬝ᵥ (model.UInst ξ *ᵥ (model.vVec x).ofLp)).re := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, fun _ ↦ rfl, fun x him ↦ ?_⟩
  have hdot : star (model.vVec x).ofLp ⬝ᵥ (fun s ↦ (chaosMonomial ξ s : ℂ)) =
      star (model.fBarComplex x ξ) := by
    simp only [dotProduct, Pi.star_apply, QuarticChaosModel.vVec_apply,
      QuarticChaosModel.fBarComplex_def, star_sum, star_mul, Complex.star_def,
      Complex.conj_ofReal, mul_comm]
  have hquad := quadratic_vecMulVec_eq_norm_sq
    (fun s ↦ (chaosMonomial ξ s : ℂ)) (model.vVec x).ofLp
  change (star (model.vVec x).ofLp ⬝ᵥ (model.UInst ξ *ᵥ (model.vVec x).ofLp)) = _ at hquad
  rw [hquad, hdot, norm_star, Complex.ofReal_re, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, him, mul_zero, add_zero, sq]

private def fBarRealMvPoly {n m : ℕ} (model : QuarticChaosModel n m) (x : Fin n → ℂ) :
    MvPolynomial (Fin m) ℝ :=
  ∑ s : ChaosTermIdx m, MvPolynomial.C (model.aS s x).re * chaosMvMonomial s

private lemma eval_fBarRealMvPoly {n m : ℕ} (model : QuarticChaosModel n m)
    (x : Fin n → ℂ) (ξ : Fin m → ℝ) :
    MvPolynomial.eval ξ (fBarRealMvPoly model x) = (model.fBarComplex x ξ).re := by
  simp only [fBarRealMvPoly, map_sum, map_mul, MvPolynomial.eval_C, eval_chaosMvMonomial,
    QuarticChaosModel.fBarComplex_def, Complex.re_sum, Complex.re_ofReal_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma totalDegree_fBarRealMvPoly_le {n m : ℕ} (model : QuarticChaosModel n m)
    (x : Fin n → ℂ) : (fBarRealMvPoly model x).totalDegree ≤ 4 :=
  totalDegree_sum_le_four Finset.univ _ fun s _ ↦ (MvPolynomial.totalDegree_mul _ _).trans
    (by rw [MvPolynomial.totalDegree_C, zero_add]; exact totalDegree_chaosMvMonomial_le s)

/-- **Lemma 1 (`\label{thm:mom-bd}`)** (Janson quartic hypercontractivity): for any `x ∈ ℂ^n` with
real-valued `f̄(x, ξ)` (`Im f̄(x, ξ) = 0`) and `q ≥ 2`,
`(𝔼[‖f̄(x, ξ)‖^q])^{1/q} ≤ (q - 1)^2 (𝔼[‖f̄(x, ξ)‖^2])^{1/2}`. -/
theorem quartic_chaos_moment_bound {n m : ℕ} (model : QuarticChaosModel n m)
    (x : Fin n → ℂ) (him : ∀ ξ : Fin m → ℝ, (model.fBarComplex x ξ).im = 0)
    {q : ℝ} (hq : 2 ≤ q) :
    (∫ ξ : EuclideanSpace ℝ (Fin m), ‖model.fBarComplex x ξ.ofLp‖ ^ q
        ∂stdGaussian (EuclideanSpace ℝ (Fin m))) ^ (1 / q) ≤
      (q - 1) ^ 2 *
        (∫ ξ : EuclideanSpace ℝ (Fin m), ‖model.fBarComplex x ξ.ofLp‖ ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin m))) ^ (1 / 2 : ℝ) := by
  have hnorm (ξ : Fin m → ℝ) : ‖model.fBarComplex x ξ‖ = |(model.fBarComplex x ξ).re| := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him ξ,
      mul_zero, add_zero, ← sq, Real.sqrt_sq_eq_abs]
  have h := ProbabilityTheory.hypercontractivity_rpow_le_of_totalDegree_le
    (totalDegree_fBarRealMvPoly_le model x) hq
  rw [show ((4 : ℕ) : ℝ) / 2 = (2 : ℝ) by norm_num, Real.rpow_two] at h
  simp_rw [hnorm, ← eval_fBarRealMvPoly]
  exact h

private lemma integrable_chaosUInst_entry {m : ℕ} (s t : ChaosTermIdx m) :
    Integrable
      (fun ξ : EuclideanSpace ℝ (Fin m) ↦
        (chaosMonomial ξ.ofLp s : ℂ) * star (chaosMonomial ξ.ofLp t : ℂ))
      (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
  (integrable_eval_mvPoly_stdGaussian (chaosMvMonomial s * chaosMvMonomial t)).ofReal.congr
    (.of_forall fun _ ↦ by simp [eval_chaosMvMonomial])

/-- **Theorem 1(b) — Second-Moment Identity** (`\label{thm:1}`, `\label{appendix:1}`):
`U = 𝔼[U(ξ)]` is positive semidefinite, and whenever `Im f̄(x, ξ) = 0` for all `ξ`,
`𝔼[|Re f̄(x, ξ)|^2] = ‖U^{1/2} v(x)‖_2^2`. -/
theorem thm1_part_b_repaired {n m : ℕ} (model : QuarticChaosModel n m) :
    model.UMean.PosSemidef ∧
      ∀ x : Fin n → ℂ, (∀ ξ : Fin m → ℝ, (model.fBarComplex x ξ).im = 0) →
        ∫ ξ : EuclideanSpace ℝ (Fin m), |(model.fBarComplex x ξ.ofLp).re| ^ 2
            ∂stdGaussian (EuclideanSpace ℝ (Fin m)) =
          ‖WithLp.toLp 2 ((CFC.sqrt model.UMean) *ᵥ (model.vVec x).ofLp)‖ ^ 2 := by
  have hpair := posSemidef_and_second_moment_of_entrywise
    (μ := stdGaussian (EuclideanSpace ℝ (Fin m)))
    (fun ξ : EuclideanSpace ℝ (Fin m) ↦ fun s : ChaosTermIdx m ↦ (chaosMonomial ξ.ofLp s : ℂ))
    integrable_chaosUInst_entry
  have hU_eq : (Matrix.of fun s t : ChaosTermIdx m ↦
      ∫ ξ : EuclideanSpace ℝ (Fin m),
        (chaosMonomial ξ.ofLp s : ℂ) * star (chaosMonomial ξ.ofLp t : ℂ)
          ∂stdGaussian (EuclideanSpace ℝ (Fin m))) = model.UMean := by
    ext s t; simp [QuarticChaosModel.UMean_apply]
  rw [hU_eq] at hpair
  refine ⟨hpair.1, fun x him ↦ (integral_congr_ae (.of_forall fun ξ ↦ ?_)).trans
    (hpair.2 (model.vVec x).ofLp)⟩
  dsimp only
  have hdot : star (model.vVec x).ofLp ⬝ᵥ (fun s ↦ (chaosMonomial ξ.ofLp s : ℂ)) =
      star (model.fBarComplex x ξ.ofLp) := by
    simp only [dotProduct, Pi.star_apply, QuarticChaosModel.vVec_apply,
      QuarticChaosModel.fBarComplex_def, star_sum, star_mul, Complex.star_def,
      Complex.conj_ofReal, mul_comm]
  rw [hdot, norm_star, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him ξ.ofLp,
    mul_zero, add_zero, sq_abs, sq]

private lemma gaussian_poly_moment_soc_tail {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) (hdeg : P.totalDegree ≤ 4)
    {rho a : ℝ} (hrho : 0 < rho) (ha : 0 < a) {sigma : ℝ} (hsigma0 : 0 ≤ sigma)
    (hl2 : ∫ ξ : EuclideanSpace ℝ σ, |MvPolynomial.eval ξ.ofLp P| ^ 2
        ∂stdGaussian (EuclideanSpace ℝ σ) = sigma ^ 2)
    (hsoc : cRho rho * sigma ≤ a) :
    (stdGaussian (EuclideanSpace ℝ σ)).real
      {ξ : EuclideanSpace ℝ σ | a ≤ |MvPolynomial.eval ξ.ofLp P|} ≤ rho := by
  set q : ℝ := qRho rho
  have hq2 : 2 ≤ q := qRho_ge_two rho
  have hq0 : 0 < q := by linarith
  have hq1 : 0 ≤ q - 1 := by linarith
  have hint_q : Integrable
      (fun ξ : EuclideanSpace ℝ σ ↦ |MvPolynomial.eval ξ.ofLp P| ^ q)
      (stdGaussian (EuclideanSpace ℝ σ)) := by
    rw [← map_pi_eq_stdGaussian (ι := σ)]
    have hcont : Continuous (fun ξ : EuclideanSpace ℝ σ ↦ |MvPolynomial.eval ξ.ofLp P| ^ q) :=
      ((continuous_eval_mvPoly P).comp (EuclideanSpace.equiv σ ℝ).continuous).abs.rpow_const
        fun _ ↦ Or.inr hq0.le
    rw [integrable_map_measure hcont.aestronglyMeasurable
      (WithLp.measurable_toLp 2 (σ → ℝ)).aemeasurable]
    obtain ⟨k, hk⟩ := exists_nat_gt q
    have hdom : Integrable (fun x : σ → ℝ ↦ (1 : ℝ) + (MvPolynomial.eval x P) ^ (2 * k))
        (Measure.pi fun _ : σ ↦ (gaussianReal 0 1 : Measure ℝ)) :=
      (integrable_const 1).add ((integrable_eval_mvPoly_pi (P ^ (2 * k))).congr
        (.of_forall fun x ↦ by simp))
    refine hdom.mono' (((continuous_eval_mvPoly P).abs.rpow_const
      fun _ ↦ Or.inr hq0.le).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    change ‖|MvPolynomial.eval x P| ^ q‖ ≤ 1 + (MvPolynomial.eval x P) ^ (2 * k)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
    have hsqk : 0 ≤ (MvPolynomial.eval x P) ^ (2 * k) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
    by_cases hle1 : |MvPolynomial.eval x P| ≤ 1
    · linarith [Real.rpow_le_one (abs_nonneg _) hle1 hq0.le]
    · push Not at hle1
      have h1 := Real.rpow_le_rpow_of_exponent_le hle1.le hk.le
      rw [Real.rpow_natCast] at h1
      have h2 : |MvPolynomial.eval x P| ^ k ≤ (MvPolynomial.eval x P) ^ (2 * k) := by
        simpa [pow_mul, sq_abs] using pow_le_pow_right₀ hle1.le (by omega : k ≤ 2 * k)
      linarith
  have hjanson := ProbabilityTheory.integral_abs_eval_rpow_le_of_totalDegree_le hdeg hq2
  rw [show q * ((4 : ℕ) : ℝ) / 2 = q * 2 by norm_num; ring, hl2,
    ← Real.rpow_natCast sigma 2, ← Real.rpow_mul hsigma0,
    show (2 : ℕ) * (q / 2) = q by push_cast; ring] at hjanson
  have hratio_eq : ((q - 1) ^ (q * 2) * sigma ^ q) / a ^ q =
      (((q - 1) ^ 2 * sigma) / a) ^ q := by
    rw [Real.div_rpow (by positivity) ha.le, Real.mul_rpow (pow_nonneg hq1 2) hsigma0,
      ← Real.rpow_natCast (q - 1) 2, ← Real.rpow_mul hq1]
    push_cast; rw [mul_comm q 2]
  have hbase_le : ((q - 1) ^ 2 * sigma) / a ≤ (q - 1) ^ 2 / cRho rho := by
    have hsig_le : sigma ≤ a / cRho rho := (le_div_iff₀' (cRho_pos hrho)).mpr hsoc
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsig_le (sq_nonneg _)) ha.le).trans_eq
      (by rw [mul_div_left_comm, mul_div_cancel_left₀ _ ha.ne'])
  calc (stdGaussian (EuclideanSpace ℝ σ)).real
        {ξ : EuclideanSpace ℝ σ | a ≤ |MvPolynomial.eval ξ.ofLp P|}
      ≤ (∫ ξ : EuclideanSpace ℝ σ, |MvPolynomial.eval ξ.ofLp P| ^ q
          ∂stdGaussian (EuclideanSpace ℝ σ)) / a ^ q := markov_rpow_prob_le hq2 ha hint_q
    _ ≤ ((q - 1) ^ (q * 2) * sigma ^ q) / a ^ q :=
        div_le_div_of_nonneg_right hjanson (Real.rpow_nonneg ha.le q)
    _ = (((q - 1) ^ 2 * sigma) / a) ^ q := hratio_eq
    _ ≤ ((q - 1) ^ 2 / cRho rho) ^ q := Real.rpow_le_rpow (by positivity) hbase_le hq0.le
    _ ≤ rho := qRho_hypercontractivity_bound hrho

/-- **Theorem 1(b) — Repaired SOC Safe Approximation** (`\label{thm:1}`, `\label{SOC constrain}`,
`\label{appendix:1}`): if `0 < ρ`, `0 < Re a_0(x)`, `Im f(x, ξ) = 0` for all `ξ`, and
`c(ρ) ‖U^{1/2} v(x)‖_2 ≤ Re a_0(x)` (stated with `‖U^{1/2} v(x)‖_2` and `0 < Re a_0(x)` matching
the proof in `\label{appendix:1}`), then `Pr(Re f(x, ξ) ≥ 0) ≤ ρ`. -/
theorem thm1_soc_safe_repaired {n m : ℕ} (model : QuarticChaosModel n m)
    {x : Fin n → ℂ} {rho : ℝ} (hrho : 0 < rho)
    (ha0_pos : 0 < (model.a0 x).re)
    (hf_im : ∀ ξ : Fin m → ℝ, (model.fComplex x ξ).im = 0)
    (hsoc :
      cRho rho * ‖WithLp.toLp 2 ((CFC.sqrt model.UMean) *ᵥ (model.vVec x).ofLp)‖ ≤
        (model.a0 x).re) :
    (stdGaussian (EuclideanSpace ℝ (Fin m))).real
      {ξ : EuclideanSpace ℝ (Fin m) | 0 ≤ (model.fComplex x ξ.ofLp).re} ≤ rho := by
  have hfbar0 : model.fBarComplex x 0 = 0 := by
    rw [QuarticChaosModel.fBarComplex_def]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rcases s with ⟨⟨⟩⟩ | i | j | k | l <;> simp
  have ha0_im : (model.a0 x).im = 0 := by
    have h0 := hf_im 0
    rw [QuarticChaosModel.fComplex_def, hfbar0, add_zero, Complex.neg_im, neg_eq_zero] at h0
    exact h0
  have hfbar_im : ∀ ξ : Fin m → ℝ, (model.fBarComplex x ξ).im = 0 := fun ξ ↦ by
    have h := congrArg Complex.im (model.fComplex_add_a0 x ξ)
    rwa [Complex.add_im, hf_im ξ, ha0_im, add_zero, eq_comm] at h
  have hl2 := (thm1_part_b_repaired model).2 x hfbar_im
  simp_rw [← eval_fBarRealMvPoly model x] at hl2
  refine (measureReal_mono fun ξ hξ ↦ ?_).trans (gaussian_poly_moment_soc_tail
    (fBarRealMvPoly model x) (totalDegree_fBarRealMvPoly_le model x)
    hrho ha0_pos (norm_nonneg _) hl2 hsoc)
  simp only [Set.mem_ofPred_eq, eval_fBarRealMvPoly, QuarticChaosModel.fComplex_def,
    Complex.add_re, Complex.neg_re] at hξ ⊢
  exact (le_abs_self _).trans' (by linarith)

/-! ### Complex-Gaussian matrix-inner moment safe approximation (`(16)` and `(18)`) -/

/-- Second-order vectorized covariance matrix `U = 𝔼[vec(M(p)) vec(M(p))^H]` over
`p ~ channelPerturbMeasure L`, indexed by `(Fin L × Fin L)` and defined entrywise (`\label{sec:3}`,
Eqs. `(16)` and `(18)`). -/
def matrixMomCov {L : ℕ} (M : ((Fin L → ℂ) × (Fin L → ℂ)) → Matrix (Fin L) (Fin L) ℂ) :
    Matrix (Fin L × Fin L) (Fin L × Fin L) ℂ :=
  Matrix.of fun ij kl ↦
    ∫ p : (Fin L → ℂ) × (Fin L → ℂ), M p ij.1 ij.2 * star (M p kl.1 kl.2)
      ∂channelPerturbMeasure L

@[simp]
theorem matrixMomCov_apply {L : ℕ}
    (M : ((Fin L → ℂ) × (Fin L → ℂ)) → Matrix (Fin L) (Fin L) ℂ)
    (ij kl : Fin L × Fin L) :
    matrixMomCov M ij kl =
      ∫ p : (Fin L → ℂ) × (Fin L → ℂ), M p ij.1 ij.2 * star (M p kl.1 kl.2)
        ∂channelPerturbMeasure L := by rfl

/-- **Complex-Gaussian Matrix-Inner Moment Safe Approximation** (`\label{main2}`,
`\label{main2_quad}`): if `M(x, y)` has real and imaginary coordinate polynomials `PRe, PIm` of
total degree `≤ 4` in `ξ = perturbToReal L (x, y)` and `Im ⟪W, M(p)⟫_ℂ = 0` for all `p`, then:
1. `U = matrixMomCov M` is positive semidefinite;
2. `𝔼[‖⟪W, M(p)⟫_ℂ‖^2] = ‖U^{1/2} vec(W)‖_2^2`;
3. For all `ρ > 0` and `a > 0`, the SOC inequality `c(ρ) ‖U^{1/2} vec(W)‖_2 ≤ a` implies
   `Pr(Re ⟪W, M(p)⟫_ℂ - a ≥ 0) ≤ ρ`. -/
theorem matrixInner_moment_soc_safe {L : ℕ}
    (M : ((Fin L → ℂ) × (Fin L → ℂ)) → Matrix (Fin L) (Fin L) ℂ)
    (PRe PIm : Fin L → Fin L → MvPolynomial (PerturbIdx L) ℝ)
    (hRe : ∀ p i j, (M p i j).re = MvPolynomial.eval (perturbToReal L p).ofLp (PRe i j))
    (hIm : ∀ p i j, (M p i j).im = MvPolynomial.eval (perturbToReal L p).ofLp (PIm i j))
    (hdegRe : ∀ i j, (PRe i j).totalDegree ≤ 4)
    (hdegIm : ∀ i j, (PIm i j).totalDegree ≤ 4) :
    (matrixMomCov M).PosSemidef ∧
      ∀ W : Matrix (Fin L) (Fin L) ℂ,
        (∀ p, (⟪W, M p⟫_ℂ).im = 0) →
        (∫ p, ‖⟪W, M p⟫_ℂ‖ ^ 2 ∂channelPerturbMeasure L =
            ‖WithLp.toLp 2
              ((CFC.sqrt (matrixMomCov M)) *ᵥ (fun ij : Fin L × Fin L ↦ W ij.1 ij.2))‖ ^ 2) ∧
          ∀ {rho a : ℝ}, 0 < rho → 0 < a →
            cRho rho *
              ‖WithLp.toLp 2
                ((CFC.sqrt (matrixMomCov M)) *ᵥ (fun ij : Fin L × Fin L ↦ W ij.1 ij.2))‖ ≤ a →
            (channelPerturbMeasure L).real {p | 0 ≤ (⟪W, M p⟫_ℂ).re - a} ≤ rho := by
  have hMp_eq (p) (i j : Fin L) : M p i j =
      (MvPolynomial.eval (perturbToReal L p).ofLp (PRe i j) : ℂ) +
        (MvPolynomial.eval (perturbToReal L p).ofLp (PIm i j) : ℂ) * Complex.I := by
    rw [← hRe p i j, ← hIm p i j]; exact (Complex.re_add_im (M p i j)).symm
  have hint_poly (Q : MvPolynomial (PerturbIdx L) ℝ) :
      Integrable (fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦
        MvPolynomial.eval (perturbToReal L p).ofLp Q) (channelPerturbMeasure L) := by
    have hg := integrable_eval_mvPoly_stdGaussian Q
    rw [← map_perturbToReal_channelPerturbMeasure L] at hg
    exact (integrable_map_measure
      ((continuous_eval_mvPoly Q).comp
        (EuclideanSpace.equiv (PerturbIdx L) ℝ).continuous).aestronglyMeasurable
      (perturbToReal L).continuous.aemeasurable).mp hg
  have hint_entry (ij kl : Fin L × Fin L) :
      Integrable (fun p ↦ M p ij.1 ij.2 * star (M p kl.1 kl.2)) (channelPerturbMeasure L) := by
    let QRe := PRe ij.1 ij.2 * PRe kl.1 kl.2 + PIm ij.1 ij.2 * PIm kl.1 kl.2
    let QIm := PIm ij.1 ij.2 * PRe kl.1 kl.2 - PRe ij.1 ij.2 * PIm kl.1 kl.2
    refine ((hint_poly QRe).ofReal.add ((hint_poly QIm).ofReal.mul_const Complex.I)).congr
      (.of_forall fun p ↦ ?_)
    dsimp [QRe, QIm]; rw [hMp_eq p ij.1 ij.2, hMp_eq p kl.1 kl.2]
    apply Complex.ext
    · simp [map_add, map_sub, map_mul]
    · simp [map_add, map_sub, map_mul]; ring
  have hpair := posSemidef_and_second_moment_of_entrywise
    (μ := channelPerturbMeasure L) (fun p (ij : Fin L × Fin L) ↦ M p ij.1 ij.2) hint_entry
  refine ⟨hpair.1, fun W hWim ↦ ?_⟩
  let vecW : Fin L × Fin L → ℂ := fun ij ↦ W ij.1 ij.2
  have hl2 : ∫ p, ‖⟪W, M p⟫_ℂ‖ ^ 2 ∂channelPerturbMeasure L =
      ‖WithLp.toLp 2 ((CFC.sqrt (matrixMomCov M)) *ᵥ vecW)‖ ^ 2 := by
    have hinner_eq (p) : ⟪W, M p⟫_ℂ = star vecW ⬝ᵥ (fun ij : Fin L × Fin L ↦ M p ij.1 ij.2) := by
      simp only [Matrix.frobenius_inner_eq_sum_conj_mul, dotProduct, Fintype.sum_prod_type,
        Pi.star_apply, RCLike.star_def, vecW]
    simp_rw [hinner_eq]; exact hpair.2 vecW
  refine ⟨hl2, fun {rho a} hrho ha hsoc ↦ ?_⟩
  let PW : MvPolynomial (PerturbIdx L) ℝ := ∑ ij : Fin L × Fin L,
    (MvPolynomial.C (W ij.1 ij.2).re * PRe ij.1 ij.2 +
      MvPolynomial.C (W ij.1 ij.2).im * PIm ij.1 ij.2)
  have hdegPW : PW.totalDegree ≤ 4 :=
    totalDegree_sum_le_four Finset.univ _ fun ij _ ↦ (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hdegRe ij.1 ij.2))
        ((MvPolynomial.totalDegree_mul _ _).trans
          (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hdegIm ij.1 ij.2)))
  have heval_PW (p) : MvPolynomial.eval (perturbToReal L p).ofLp PW = (⟪W, M p⟫_ℂ).re := by
    simp only [PW, map_sum, map_add, map_mul, MvPolynomial.eval_C, ← hRe p, ← hIm p,
      Matrix.frobenius_inner_eq_sum_conj_mul, Fintype.sum_prod_type, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hcont_abs : Continuous (fun ξ : EuclideanSpace ℝ (PerturbIdx L) ↦
      |MvPolynomial.eval ξ.ofLp PW|) :=
    ((continuous_eval_mvPoly PW).comp (EuclideanSpace.equiv (PerturbIdx L) ℝ).continuous).abs
  have hcont_sq : Continuous (fun ξ : EuclideanSpace ℝ (PerturbIdx L) ↦
      |MvPolynomial.eval ξ.ofLp PW| ^ 2) := hcont_abs.pow 2
  have hl2_std : ∫ ξ : EuclideanSpace ℝ (PerturbIdx L), |MvPolynomial.eval ξ.ofLp PW| ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (PerturbIdx L)) =
      ‖WithLp.toLp 2 ((CFC.sqrt (matrixMomCov M)) *ᵥ vecW)‖ ^ 2 := by
    rw [← map_perturbToReal_channelPerturbMeasure L,
      integral_map (perturbToReal L).continuous.aemeasurable hcont_sq.aestronglyMeasurable, ← hl2]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    rw [heval_PW p, sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hWim p]; ring
  have hprob_pull : (channelPerturbMeasure L).real
      {p | a ≤ |MvPolynomial.eval (perturbToReal L p).ofLp PW|} =
      (stdGaussian (EuclideanSpace ℝ (PerturbIdx L))).real
        {ξ | a ≤ |MvPolynomial.eval ξ.ofLp PW|} := by
    rw [← map_perturbToReal_channelPerturbMeasure L, Measure.real, Measure.real,
      Measure.map_apply (perturbToReal L).continuous.measurable
        (isClosed_le continuous_const hcont_abs).measurableSet]
    rfl
  refine (measureReal_mono fun p hp ↦ ?_).trans
    (hprob_pull.trans_le (gaussian_poly_moment_soc_tail PW hdegPW hrho ha (norm_nonneg _)
      hl2_std hsoc))
  simp only [Set.mem_ofPred_eq, heval_PW p] at hp ⊢
  exact (le_abs_self _).trans' (by linarith)

/-- Concrete non-vacuity witness for `matrixInner_moment_soc_safe` on `L = 1` with a genuine
non-constant linear real-Gaussian perturbation matrix `M(x, y)_{0,0} = √2 Re(x_0)`. -/
theorem exists_matrixInner_moment_soc_safe_witness :
    ∃ (M : ((Fin 1 → ℂ) × (Fin 1 → ℂ)) → Matrix (Fin 1) (Fin 1) ℂ)
      (PRe PIm : Fin 1 → Fin 1 → MvPolynomial (PerturbIdx 1) ℝ)
      (W : Matrix (Fin 1) (Fin 1) ℂ),
      W ≠ 0 ∧
      (∀ p i j, (M p i j).re = MvPolynomial.eval (perturbToReal 1 p).ofLp (PRe i j)) ∧
      (∀ p i j, (M p i j).im = MvPolynomial.eval (perturbToReal 1 p).ofLp (PIm i j)) ∧
      (∀ i j, (PRe i j).totalDegree ≤ 4) ∧
      (∀ i j, (PIm i j).totalDegree ≤ 4) ∧
      (∀ p, (⟪W, M p⟫_ℂ).im = 0) ∧
      (channelPerturbMeasure 1).real {p | 0 ≤ (⟪W, M p⟫_ℂ).re - cRho (1 / 4) *
        ‖WithLp.toLp 2
          ((CFC.sqrt (matrixMomCov M)) *ᵥ (fun ij : Fin 1 × Fin 1 ↦ W ij.1 ij.2))‖ - 1} ≤
        1 / 4 := by
  let idx0 : PerturbIdx 1 := Sum.inl (Sum.inl 0)
  let M : ((Fin 1 → ℂ) × (Fin 1 → ℂ)) → Matrix (Fin 1) (Fin 1) ℂ :=
    fun p ↦ Matrix.of fun _ _ ↦ ((perturbToReal 1 p idx0 : ℝ) : ℂ)
  let PRe : Fin 1 → Fin 1 → MvPolynomial (PerturbIdx 1) ℝ := fun _ _ ↦ MvPolynomial.X idx0
  let PIm : Fin 1 → Fin 1 → MvPolynomial (PerturbIdx 1) ℝ := fun _ _ ↦ 0
  let W : Matrix (Fin 1) (Fin 1) ℂ := 1
  have hRe : ∀ p i j, (M p i j).re = MvPolynomial.eval (perturbToReal 1 p).ofLp (PRe i j) :=
    fun _ _ _ ↦ by simp [M, PRe]
  have hIm : ∀ p i j, (M p i j).im = MvPolynomial.eval (perturbToReal 1 p).ofLp (PIm i j) :=
    fun _ _ _ ↦ by simp [M, PIm]
  have hdegRe : ∀ i j, (PRe i j).totalDegree ≤ 4 := fun _ _ ↦
    (MvPolynomial.totalDegree_X (R := ℝ) idx0).le.trans (by omega)
  have hdegIm : ∀ i j, (PIm i j).totalDegree ≤ 4 := fun _ _ ↦ by simp [PIm]
  have hWim : ∀ p, (⟪W, M p⟫_ℂ).im = 0 := fun _ ↦ by simp [W, M]
  have hmain := (matrixInner_moment_soc_safe M PRe PIm hRe hIm hdegRe hdegIm).2 W hWim
  set a : ℝ := cRho (1 / 4) *
    ‖WithLp.toLp 2 ((CFC.sqrt (matrixMomCov M)) *ᵥ (fun ij : Fin 1 × Fin 1 ↦ W ij.1 ij.2))‖ + 1
  have ha_pos : 0 < a := by
    have hc : 0 < cRho (1 / 4) := cRho_pos (by norm_num)
    dsimp [a]; positivity
  have hbound := hmain.2 (by norm_num : (0 : ℝ) < 1 / 4) ha_pos (by dsimp [a]; linarith)
  refine ⟨M, PRe, PIm, W, fun h ↦ by simpa [W] using congrArg (fun A ↦ A 0 0) h,
    hRe, hIm, hdegRe, hdegIm, hWim, ?_⟩
  convert hbound using 2
  ext p; simp only [Set.mem_ofPred_eq, a]; constructor <;> intro h <;> linarith

end Papers.arxiv_2101_06907

end
