module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Xu, "Fourier orthogonal series on a
   paraboloid", arXiv:2108.00247, https://arxiv.org/abs/2108.00247. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00247.SolidCarriers
public import PaperLib.Analysis.OrthogonalPolynomials.UnitBallJacobi
public import PaperLib.Analysis.OrthogonalPolynomials.ZonalGegenbauer
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.RingTheory.Binomial
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Orthogonal Polynomial Basis and Dimension on the Solid Paraboloid

This module formalizes polynomial evaluation injectivity, Stone--Weierstrass density, orthogonal
Jacobi--unit-ball polynomials (Proposition 4.1), exact dimension $\binom{n + d}{n}$, and the
$t$-marginal weight divergence witness on $\mathbb{V}^{d+1}$ (`main.tex:1097--1134`) of Yuan Xu,
*Fourier orthogonal series on a paraboloid* (`arXiv:2108.00247v1`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2108_00247.solidPolyEval`,
  `Papers.arxiv_2108_00247.solidPolyEval_injective`,
  `Papers.arxiv_2108_00247.solidPolyEval_range_topologicalClosure`,
  `Papers.arxiv_2108_00247.solidPolyLeSubmodule`,
  `Papers.arxiv_2108_00247.solidOrthSubmodule`,
  `Papers.arxiv_2108_00247.solidBasisPoly`,
  `Papers.arxiv_2108_00247.solidBasisFun`,
  `Papers.arxiv_2108_00247.solidBasisNormSq`,
  `Papers.arxiv_2108_00247.solidOrthBasis`,
  `Papers.arxiv_2108_00247.finrank_solidOrthSubmodule`, and
  `Papers.arxiv_2108_00247.solidMarginalWeight_lintegral_eq_top_witness`.

## Formalization Notes

At $d = 2$, $\beta = -5/4$, $\mu = -3/8$, $\gamma = 0$, the hypotheses $\beta > -(d + 1)/2$ and
$\mu > -1/2$ hold while $\beta + \mu + (d - 1)/2 = -9/8 \le -1$, so the $t$-marginal weight
diverges (`solidMarginalWeight_lintegral_eq_top_witness`). Proposition 4.1 holds sharply under
$-((d + 1) / 2) < \beta + \mu$, with a convenience corollary for $\mu \ge 0$ and
$-((d + 1) / 2) < \beta$.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_00247

open Finset MeasureTheory Metric Set
open scoped ENNReal Nat Polynomial RealInnerProductSpace Topology

/-! ## 2. Polynomial Subspaces, Orthogonal Basis, and Dimension (Proposition 4.1) -/

/-- Evaluation algebra homomorphism from polynomials in `(x, t) ∈ ℝ^d × ℝ` to continuous
functions on `paraboloidSolid d`. -/
def solidPolyEval (d : ℕ) : MvPolynomial (Fin d ⊕ Unit) ℝ →ₐ[ℝ] C(paraboloidSolid d, ℝ) :=
  MvPolynomial.aeval (Sum.elim
    (fun i ↦ ⟨fun p ↦ p.1.1 i,
      (EuclideanSpace.proj i).continuous.comp (continuous_fst.comp continuous_subtype_val)⟩)
    (fun _ ↦ ⟨fun p ↦ p.1.2, continuous_snd.comp continuous_subtype_val⟩))

/-- Definitional unfolding of `solidPolyEval`. -/
theorem solidPolyEval_def (d : ℕ) :
    solidPolyEval d = MvPolynomial.aeval (Sum.elim
      (fun i ↦ ⟨fun p ↦ p.1.1 i,
        (EuclideanSpace.proj i).continuous.comp (continuous_fst.comp continuous_subtype_val)⟩)
      (fun _ ↦ ⟨fun p ↦ p.1.2, continuous_snd.comp continuous_subtype_val⟩)) := by rfl

@[simp]
theorem solidPolyEval_apply (d : ℕ) (P : MvPolynomial (Fin d ⊕ Unit) ℝ)
    (p : paraboloidSolid d) :
    solidPolyEval d P p = MvPolynomial.eval (Sum.elim (fun i ↦ p.1.1 i) (fun _ ↦ p.1.2)) P := by
  rw [solidPolyEval_def, ← ContinuousMap.evalAlgHom_apply ℝ ℝ p, MvPolynomial.comp_aeval_apply]
  simp only [ContinuousMap.evalAlgHom_apply, MvPolynomial.aeval_eq_eval]
  have hf : (fun s : Fin d ⊕ Unit ↦ (Sum.elim
      (fun i ↦ (⟨fun q ↦ q.1.1 i,
        (EuclideanSpace.proj i).continuous.comp (continuous_fst.comp continuous_subtype_val)⟩ :
          C(paraboloidSolid d, ℝ)))
      (fun _ ↦ ⟨fun q ↦ q.1.2, continuous_snd.comp continuous_subtype_val⟩) s) p) =
      Sum.elim (fun i ↦ p.1.1 i) (fun _ ↦ p.1.2) := by ext (i | _) <;> rfl
  rw [hf]

theorem solidPolyEval_X_inl (d : ℕ) (i : Fin d) (p : paraboloidSolid d) :
    solidPolyEval d (MvPolynomial.X (Sum.inl i)) p = p.1.1 i := by simp

theorem solidPolyEval_X_inr (d : ℕ) (u : Unit) (p : paraboloidSolid d) :
    solidPolyEval d (MvPolynomial.X (Sum.inr u)) p = p.1.2 := by simp

/-- Injectivity of `solidPolyEval d` on `MvPolynomial (Fin d ⊕ Unit) ℝ`. -/
theorem solidPolyEval_injective (d : ℕ) : Function.Injective (solidPolyEval d) := by
  rw [injective_iff_map_eq_zero]; intro P hP; rw [MvPolynomial.funext_iff]; intro y
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ y (Sum.inl i))
  let c : ℝ := y (Sum.inr ())
  set r : ℝ := (4 * ‖v‖ + 4 * |c - 1 / 2| + 4)⁻¹
  let f : Fin d ⊕ Unit → ℝ[X] := Sum.elim (fun i ↦ Polynomial.C (y (Sum.inl i)) * Polynomial.X)
    (fun _ ↦ Polynomial.C (1 / 2 : ℝ) + Polynomial.C (c - 1 / 2) * Polynomial.X)
  have hQ_eval : ∀ (R : MvPolynomial (Fin d ⊕ Unit) ℝ) (s : ℝ),
      (MvPolynomial.aeval f R).eval s = MvPolynomial.eval
        (Sum.elim (fun i ↦ y (Sum.inl i) * s) (fun _ ↦ 1 / 2 + (c - 1 / 2) * s)) R := by
    intro R s; induction R using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      cases i with
      | inl j =>
        simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, hp, MvPolynomial.eval_X, Sum.elim_inl, f]
      | inr u =>
        simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_X, hp, MvPolynomial.eval_X, Sum.elim_inr, f]
  have hQ0 : MvPolynomial.aeval f P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _
      ((Set.Ioo_infinite (by linarith [show 0 < r from inv_pos.mpr (by positivity)] : -r < r)).mono
        fun s hs ↦ ?_)
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, hQ_eval P s]
    have hs_abs : |s| < r := abs_lt.mpr hs
    have hden : 0 < 4 * ‖v‖ + 4 * |c - 1 / 2| + 4 := by positivity
    have hmul_lt : ∀ a : ℝ, 0 ≤ a → a ≤ ‖v‖ + |c - 1 / 2| → |s| * a < 1 / 4 := fun a ha0 ha ↦ by
      have h1 : |s| * a ≤ r * a := mul_le_mul_of_nonneg_right hs_abs.le ha0
      have h2 : r * a = a / (4 * ‖v‖ + 4 * |c - 1 / 2| + 4) := by dsimp [r]; ring
      have h3 : a / (4 * ‖v‖ + 4 * |c - 1 / 2| + 4) < 1 / 4 := by
        rw [div_lt_div_iff₀ hden (by norm_num)]; linarith
      exact h1.trans_lt (h2 ▸ h3)
    have hv_lt : |s| * ‖v‖ < 1 / 4 :=
      hmul_lt ‖v‖ (norm_nonneg v) (le_add_of_nonneg_right (abs_nonneg _))
    have hc_lt : |s| * |c - 1 / 2| < 1 / 4 :=
      hmul_lt |c - 1 / 2| (abs_nonneg _) (le_add_of_nonneg_left (norm_nonneg _))
    have hnorm_sv : ‖s • v‖ ^ 2 < 1 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow]
      nlinarith [sq_lt_sq₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 4) |>.mpr hv_lt]
    have ht_abs : |(c - 1 / 2) * s| < 1 / 4 := by rw [abs_mul, mul_comm]; exact hc_lt
    have ht_bounds : 1 / 4 < 1 / 2 + (c - 1 / 2) * s ∧ 1 / 2 + (c - 1 / 2) * s < 3 / 4 := by
      have := abs_lt.mp ht_abs; constructor <;> linarith
    have hmem : (s • v, 1 / 2 + (c - 1 / 2) * s) ∈ paraboloidSolid d :=
      mem_paraboloidSolid_iff.mpr ⟨by dsimp only; linarith, by dsimp only; linarith,
        by dsimp only; linarith⟩
    have hval := congrArg (fun f : C(paraboloidSolid d, ℝ) ↦
      f ⟨(s • v, 1 / 2 + (c - 1 / 2) * s), hmem⟩) hP
    rw [solidPolyEval_apply, ContinuousMap.zero_apply] at hval
    have hfun_eq : (Sum.elim (fun i ↦ (s • v) i) (fun _ ↦ 1 / 2 + (c - 1 / 2) * s) :
        Fin d ⊕ Unit → ℝ) =
        Sum.elim (fun i ↦ y (Sum.inl i) * s) (fun _ ↦ 1 / 2 + (c - 1 / 2) * s) := by
      ext (i | u) <;> simp [v, mul_comm]
    rwa [← hfun_eq]
  have h1 := congrArg (Polynomial.eval 1) hQ0
  rw [hQ_eval P 1, Polynomial.eval_zero] at h1
  have hy_eq : (Sum.elim (fun i ↦ y (Sum.inl i) * 1) (fun _ ↦ 1 / 2 + (c - 1 / 2) * 1) :
      Fin d ⊕ Unit → ℝ) = y := by ext (i | u) <;> simp [c]
  rwa [hy_eq] at h1

/-- Polynomial restrictions separate points on `paraboloidSolid d`. -/
theorem solidPolyEval_range_separatesPoints (d : ℕ) :
    (solidPolyEval d).range.SeparatesPoints := by
  intro p q hpq; have hval : p.1 ≠ q.1 := Subtype.coe_ne_coe.mpr hpq
  by_cases hfst : p.1.1 ≠ q.1.1
  · obtain ⟨i, hi⟩ : ∃ i : Fin d, p.1.1 i ≠ q.1.1 i := by
      by_contra! h; exact hfst (PiLp.ext h)
    exact ⟨solidPolyEval d (MvPolynomial.X (Sum.inl i)),
      Set.mem_image_of_mem _ (AlgHom.mem_range_self _ _), by simpa using hi⟩
  · push Not at hfst
    exact ⟨solidPolyEval d (MvPolynomial.X (Sum.inr ())),
      Set.mem_image_of_mem _ (AlgHom.mem_range_self _ _),
      by simpa using fun hs ↦ hval (Prod.ext hfst hs)⟩

/-- Stone--Weierstrass uniform density of restricted polynomials in `C(paraboloidSolid d, ℝ)`. -/
theorem solidPolyEval_range_topologicalClosure (d : ℕ) :
    (solidPolyEval d).range.topologicalClosure = ⊤ :=
  ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _
    (solidPolyEval_range_separatesPoints d)

/-- Subspace of polynomials of total degree at most `n` in `(x, t)` restricted to
`paraboloidSolid d`. -/
def solidPolyLeSubmodule (d n : ℕ) : Submodule ℝ C(paraboloidSolid d, ℝ) :=
  (MvPolynomial.restrictTotalDegree (Fin d ⊕ Unit) ℝ n).map (solidPolyEval d).toLinearMap

/-- Definitional unfolding of `solidPolyLeSubmodule`. -/
theorem solidPolyLeSubmodule_def (d n : ℕ) :
    solidPolyLeSubmodule d n =
      (MvPolynomial.restrictTotalDegree (Fin d ⊕ Unit) ℝ n).map (solidPolyEval d).toLinearMap :=
  by rfl

@[simp]
theorem mem_solidPolyLeSubmodule_iff {d n : ℕ} {f : C(paraboloidSolid d, ℝ)} :
    f ∈ solidPolyLeSubmodule d n ↔
      ∃ P : MvPolynomial (Fin d ⊕ Unit) ℝ, P.totalDegree ≤ n ∧ solidPolyEval d P = f := by
  rw [solidPolyLeSubmodule_def, Submodule.mem_map]; simp [MvPolynomial.mem_restrictTotalDegree]

theorem solidPolyLeSubmodule_mono {d m n : ℕ} (hmn : m ≤ n) :
    solidPolyLeSubmodule d m ≤ solidPolyLeSubmodule d n := by
  rintro f hf; obtain ⟨P, hP, rfl⟩ := mem_solidPolyLeSubmodule_iff.mp hf
  exact mem_solidPolyLeSubmodule_iff.mpr ⟨P, hP.trans hmn, rfl⟩

/-- Finite-dimensionality of `solidPolyLeSubmodule d n`. -/
instance instFiniteDimensionalSolidPolyLeSubmodule (d n : ℕ) :
    FiniteDimensional ℝ (solidPolyLeSubmodule d n) := by
  rw [solidPolyLeSubmodule_def]; infer_instance

/-- Dimension `choose (n + d + 1) (d + 1)` of `solidPolyLeSubmodule d n`. -/
theorem finrank_solidPolyLeSubmodule (d n : ℕ) :
    Module.finrank ℝ (solidPolyLeSubmodule d n) = Nat.choose (n + d + 1) (d + 1) := by
  rw [solidPolyLeSubmodule_def,
    ← ((MvPolynomial.restrictTotalDegree (Fin d ⊕ Unit) ℝ n).equivMapOfInjective
      (solidPolyEval d).toLinearMap (solidPolyEval_injective d)).finrank_eq,
    TauCeti.finrank_restrictTotalDegree, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
    add_assoc]

/-- Continuous linear functional `f ↦ ∫ f * g ∂(paraboloidSolidMeasure d β γ μ)` when the measure
is a probability measure, and `0` outside the integrable parameter range. -/
def solidInnerRight (d : ℕ) (β γ μ : ℝ) (g : C(paraboloidSolid d, ℝ)) :
    C(paraboloidSolid d, ℝ) →ₗ[ℝ] ℝ := by
  classical
  exact if h : IsProbabilityMeasure (paraboloidSolidMeasure d β γ μ) then
    { toFun := fun f ↦ ∫ p, f p * g p ∂(paraboloidSolidMeasure d β γ μ)
      map_add' := fun f₁ f₂ ↦ by
        simp only [ContinuousMap.add_apply, add_mul]
        exact integral_add
          ((f₁.continuous.mul g.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
          ((f₂.continuous.mul g.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun c f ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply,
          integral_const_mul] }
  else 0

@[simp]
theorem solidInnerRight_apply {d : ℕ} {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ)
    (g f : C(paraboloidSolid d, ℝ)) :
    solidInnerRight d β γ μ g f = ∫ p, f p * g p ∂(paraboloidSolidMeasure d β γ μ) := by
  classical
  have hprob := isProbabilityMeasure_paraboloidSolidMeasure hβμ hγ hμ
  simp [solidInnerRight, hprob]

/-- Orthogonal polynomial subspace `V_n(V^{d + 1}, W_{β, γ, μ})` of exact degree `n` on
`paraboloidSolid d` with respect to `paraboloidSolidMeasure d β γ μ`. -/
def solidOrthSubmodule (d : ℕ) (β γ μ : ℝ) (n : ℕ) : Submodule ℝ C(paraboloidSolid d, ℝ) :=
  solidPolyLeSubmodule d n ⊓
    ⨅ m < n, ⨅ g ∈ solidPolyLeSubmodule d m, LinearMap.ker (solidInnerRight d β γ μ g)

/-- Definitional unfolding of `solidOrthSubmodule`. -/
theorem solidOrthSubmodule_def (d : ℕ) (β γ μ : ℝ) (n : ℕ) :
    solidOrthSubmodule d β γ μ n =
      solidPolyLeSubmodule d n ⊓
        ⨅ m < n, ⨅ g ∈ solidPolyLeSubmodule d m, LinearMap.ker (solidInnerRight d β γ μ g) :=
  by rfl

theorem solidOrthSubmodule_le_solidPolyLeSubmodule (d : ℕ) (β γ μ : ℝ) (n : ℕ) :
    solidOrthSubmodule d β γ μ n ≤ solidPolyLeSubmodule d n := by
  rw [solidOrthSubmodule_def]; exact inf_le_left

@[simp]
theorem solidOrthSubmodule_zero (d : ℕ) (β γ μ : ℝ) :
    solidOrthSubmodule d β γ μ 0 = solidPolyLeSubmodule d 0 := by
  rw [solidOrthSubmodule_def]; simp

/-- Integral orthogonality characterization of `solidOrthSubmodule d β γ μ n`. -/
theorem mem_solidOrthSubmodule_iff {d : ℕ} {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ)
    {n : ℕ} {f : C(paraboloidSolid d, ℝ)} :
    f ∈ solidOrthSubmodule d β γ μ n ↔
      f ∈ solidPolyLeSubmodule d n ∧
        ∀ m < n, ∀ g ∈ solidPolyLeSubmodule d m,
          ∫ p, f p * g p ∂(paraboloidSolidMeasure d β γ μ) = 0 := by
  rw [solidOrthSubmodule_def, Submodule.mem_inf]
  simp [Submodule.mem_iInf, LinearMap.mem_ker, solidInnerRight_apply hβμ hγ hμ]

/-- Finite-dimensionality of `solidOrthSubmodule d β γ μ n`. -/
instance instFiniteDimensionalSolidOrthSubmodule (d : ℕ) (β γ μ : ℝ) (n : ℕ) :
    FiniteDimensional ℝ (solidOrthSubmodule d β γ μ n) :=
  Module.Finite.of_injective
    (Submodule.inclusion (solidOrthSubmodule_le_solidPolyLeSubmodule d β γ μ n))
    (Submodule.inclusion_injective _)

/-- Distinct-degree spaces `solidOrthSubmodule d β γ μ n` and `solidOrthSubmodule d β γ μ n'`
are orthogonal with respect to `paraboloidSolidMeasure d β γ μ`. -/
theorem integral_mul_eq_zero_of_mem_solidOrthSubmodule_of_ne {d : ℕ} {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ)
    {n n' : ℕ} (hne : n ≠ n') {f g : C(paraboloidSolid d, ℝ)}
    (hf : f ∈ solidOrthSubmodule d β γ μ n) (hg : g ∈ solidOrthSubmodule d β γ μ n') :
    ∫ p, f p * g p ∂(paraboloidSolidMeasure d β γ μ) = 0 := by
  rcases lt_trichotomy n n' with hlt | rfl | hgt
  · have h := (mem_solidOrthSubmodule_iff hβμ hγ hμ).mp hg |>.2 n hlt f
      ((mem_solidOrthSubmodule_iff hβμ hγ hμ).mp hf).1
    simpa [mul_comm] using h
  · exact (hne rfl).elim
  · exact (mem_solidOrthSubmodule_iff hβμ hγ hμ).mp hf |>.2 n' hgt g
      ((mem_solidOrthSubmodule_iff hβμ hγ hμ).mp hg).1

private def solidLiftTimePoly (d : ℕ) : ℝ[X] →ₐ[ℝ] MvPolynomial (Fin d ⊕ Unit) ℝ :=
  Polynomial.aeval (1 - MvPolynomial.C (2 : ℝ) * MvPolynomial.X (Sum.inr ()))

private lemma totalDegree_solidLiftTimePoly_le (d : ℕ) (Q : ℝ[X]) :
    (solidLiftTimePoly d Q).totalDegree ≤ Q.natDegree := by
  have hlin : (1 - MvPolynomial.C (2 : ℝ) *
      MvPolynomial.X (Sum.inr () : Fin d ⊕ Unit)).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (by simp) ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_
  have hk_le : k ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [map_mul, map_pow, solidLiftTimePoly, Polynomial.aeval_C, Polynomial.aeval_X,
    MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact ((MvPolynomial.totalDegree_pow _ _).trans
    (by simpa using Nat.mul_le_mul_left k hlin)).trans hk_le

/-- Polynomial representative `Q_{m, P}^n(x, t)` in `MvPolynomial (Fin d ⊕ Unit) ℝ` of the
Jacobi--unit-ball basis element `(4.4)`. -/
def solidBasisPoly (d : ℕ) (β γ μ : ℝ) (m n : ℕ) (P : MvPolynomial (Fin d) ℝ) :
    MvPolynomial (Fin d ⊕ Unit) ℝ :=
  solidLiftTimePoly d
    (Polynomial.jacobiPoly ℝ ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n - m)) *
    UnitBallJacobi.paraboloidBallLift P m

/-- Definitional unfolding of `solidBasisPoly`. -/
theorem solidBasisPoly_def (d : ℕ) (β γ μ : ℝ) (m n : ℕ) (P : MvPolynomial (Fin d) ℝ) :
    solidBasisPoly d β γ μ m n P =
      Polynomial.aeval (1 - MvPolynomial.C (2 : ℝ) * MvPolynomial.X (Sum.inr ()))
        (Polynomial.jacobiPoly ℝ ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n - m)) *
        UnitBallJacobi.paraboloidBallLift P m := by rfl

theorem totalDegree_solidBasisPoly_le (d : ℕ) (β γ μ : ℝ) {m n : ℕ} (hmn : m ≤ n)
    {P : MvPolynomial (Fin d) ℝ} :
    (solidBasisPoly d β γ μ m n P).totalDegree ≤ n := by
  rw [solidBasisPoly]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : (solidLiftTimePoly d
      (Polynomial.jacobiPoly ℝ ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n - m))).totalDegree ≤
      n - m :=
    (totalDegree_solidLiftTimePoly_le d _).trans
      (Polynomial.natDegree_jacobiPoly_le ℝ _ γ (n - m))
  have h2 := UnitBallJacobi.totalDegree_paraboloidBallLift_le P m; omega

/-- Continuous Jacobi--unit-ball basis function `Q_{m, P}^n` on `paraboloidSolid d`. -/
def solidBasisFun (d : ℕ) (β γ μ : ℝ) (m n : ℕ) (P : MvPolynomial (Fin d) ℝ) :
    C(paraboloidSolid d, ℝ) :=
  solidPolyEval d (solidBasisPoly d β γ μ m n P)

/-- Definitional unfolding of `solidBasisFun`. -/
theorem solidBasisFun_def (d : ℕ) (β γ μ : ℝ) (m n : ℕ) (P : MvPolynomial (Fin d) ℝ) :
    solidBasisFun d β γ μ m n P = solidPolyEval d (solidBasisPoly d β γ μ m n P) := by rfl

@[simp]
theorem solidBasisFun_apply (d : ℕ) (β γ μ : ℝ) (m n : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (p : paraboloidSolid d) :
    solidBasisFun d β γ μ m n P p =
      (Polynomial.jacobiPoly ℝ ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n - m)).eval
          (1 - 2 * p.1.2) *
        MvPolynomial.eval (Sum.elim (fun i ↦ p.1.1 i) (fun _ ↦ p.1.2))
          (UnitBallJacobi.paraboloidBallLift P m) := by
  rw [solidBasisFun_def, solidPolyEval_apply, solidBasisPoly, map_mul]; congr 1
  rw [solidLiftTimePoly, ← MvPolynomial.aeval_eq_eval]
  have hev := (Polynomial.aeval_algHom_apply
    (MvPolynomial.aeval (Sum.elim (fun i ↦ p.1.1 i) (fun _ ↦ p.1.2)))
    (1 - MvPolynomial.C (2 : ℝ) * MvPolynomial.X (Sum.inr ()))
    (Polynomial.jacobiPoly ℝ ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n - m))).symm
  simpa [Polynomial.coe_aeval_eq_eval] using hev

private lemma eval_zero_paraboloidBallLift {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) {m : ℕ}
    {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ UnitBallJacobi.ballOrthogonalSubmodule d μ m) :
    MvPolynomial.eval (fun _ : Fin d ⊕ Unit ↦ (0 : ℝ)) (UnitBallJacobi.paraboloidBallLift P m) =
      if m = 0 then MvPolynomial.eval 0 P else 0 := by
  let _ := hμ
  rcases eq_or_ne m 0 with rfl | hm0
  · have hP0 := UnitBallJacobi.ballOrthogonalSubmodule_le_polyLeSubmodule d μ 0 hP
    rw [UnitBallJacobi.mem_polyLeSubmodule, Nat.le_zero,
      MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hP0
    rw [hP0, UnitBallJacobi.paraboloidBallLift_def]; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hm0 h).elim),
      UnitBallJacobi.paraboloidBallLift_def, map_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [map_mul, map_pow, MvPolynomial.eval_X]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk.1) with rfl | hkm
    · rw [MvPolynomial.eval_rename]
      have hhom := MvPolynomial.homogeneousComponent_isHomogeneous k P
      have hzero := hhom.eval_smul 0 (fun _ : Fin d ↦ (0 : ℝ))
      simp only [zero_pow hm0] at hzero
      change MvPolynomial.eval (0 : Fin d → ℝ) (MvPolynomial.homogeneousComponent k P) * _ = 0
      have hz0 : (0 : Fin d → ℝ) = (0 : ℝ) • fun _ ↦ (0 : ℝ) := by simp
      rw [hz0, hzero, zero_mul, zero_mul]
    · have hpos : 0 < (m - k) / 2 := by obtain ⟨l, hl⟩ := hk.2; omega
      rw [zero_pow hpos.ne', mul_zero]

/-- Scaled-point evaluation formula `(4.4)` for `solidBasisFun` at EVERY `p : paraboloidSolid d`,
including the vertex `p.1.2 = 0`. -/
theorem solidBasisFun_apply_scaledPoint {d : ℕ} {β γ μ : ℝ} (hμ : -1 / 2 < μ) {m : ℕ}
    {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ UnitBallJacobi.ballOrthogonalSubmodule d μ m)
    (n : ℕ) (p : paraboloidSolid d) :
    solidBasisFun d β γ μ m n P p =
      (Polynomial.jacobiPoly ℝ ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n - m)).eval
          (1 - 2 * p.1.2) *
        p.1.2 ^ ((m : ℝ) / 2) * MvPolynomial.eval (solidScaledPoint d p) P := by
  rw [solidBasisFun_apply, mul_assoc]; congr 1
  rcases eq_or_lt_of_le (paraboloidSolid_snd_nonneg d p) with hp0 | hp_pos
  · have hx0 : p.1.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (hp0 ▸ paraboloidSolid_norm_sq_le d p) (sq_nonneg _)))
    have hsp0 : solidScaledPoint d p = 0 := by
      rw [solidScaledPoint_def, ite_eq_left_iff.mpr (fun h ↦ (h hp0.symm).elim)]
    have harg : (Sum.elim (fun i ↦ p.1.1 i) (fun _ ↦ p.1.2) : Fin d ⊕ Unit → ℝ) =
        fun _ ↦ (0 : ℝ) := by ext (i | u) <;> simp [hx0, ← hp0]
    rw [harg, eval_zero_paraboloidBallLift hμ hP, ← hp0, hsp0]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · simp [hm0, Real.zero_rpow (div_ne_zero (Nat.cast_ne_zero.mpr hm0) two_ne_zero)]
  · have hsp : solidScaledPoint d p = (Real.sqrt p.1.2)⁻¹ • p.1.1 := by
      rw [solidScaledPoint_def, ite_eq_right_iff.mpr (fun h ↦ (hp_pos.ne' h).elim)]
    rw [hsp]; exact UnitBallJacobi.eval_paraboloidBallLift hμ hP p.1.1 hp_pos

theorem solidBasisFun_paraboloidSolidMk {d : ℕ} {β γ μ : ℝ} (hμ : -1 / 2 < μ) {m : ℕ}
    {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ UnitBallJacobi.ballOrthogonalSubmodule d μ m)
    (n : ℕ) (y : EuclideanSpace ℝ (Fin d))
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    solidBasisFun d β γ μ m n P (paraboloidSolidMk d y hy t ht) =
      (Polynomial.jacobiPoly ℝ ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n - m)).eval (1 - 2 * t) *
        t ^ ((m : ℝ) / 2) * MvPolynomial.eval y P := by
  rw [solidBasisFun_apply_scaledPoint hμ hP n]
  simp only [coe_paraboloidSolidMk, paraboloidSolidMap_apply]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rcases eq_or_ne m 0 with rfl | hm0
    · have hP0 := UnitBallJacobi.ballOrthogonalSubmodule_le_polyLeSubmodule d μ 0 hP
      rw [UnitBallJacobi.mem_polyLeSubmodule, Nat.le_zero,
        MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hP0
      rw [hP0]; simp
    · simp [Real.zero_rpow (div_ne_zero (Nat.cast_ne_zero.mpr hm0) two_ne_zero)]
  · rw [solidScaledPoint_paraboloidSolidMk d y hy ht ht0]

theorem solidBasisFun_mem_solidPolyLeSubmodule (d : ℕ) (β γ μ : ℝ) {m n : ℕ} (hmn : m ≤ n)
    (P : MvPolynomial (Fin d) ℝ) :
    solidBasisFun d β γ μ m n P ∈ solidPolyLeSubmodule d n :=
  mem_solidPolyLeSubmodule_iff.mpr
    ⟨solidBasisPoly d β γ μ m n P, totalDegree_solidBasisPoly_le d β γ μ hmn, rfl⟩

/-- Squared norm `h_{m, n}^{β, γ, μ}` (`(4.5)`) of `solidBasisFun`. -/
def solidBasisNormSq (d : ℕ) (β γ μ : ℝ) (m n : ℕ) : ℝ :=
  (Polynomial.jacobiBetaConst (β + μ + ((d : ℝ) - 1) / 2) γ /
      Polynomial.jacobiBetaConst ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ) *
    Polynomial.normalizedJacobiNormSq ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n - m)

/-- Definitional unfolding of `solidBasisNormSq`. -/
theorem solidBasisNormSq_def (d : ℕ) (β γ μ : ℝ) (m n : ℕ) :
    solidBasisNormSq d β γ μ m n =
      (Polynomial.jacobiBetaConst (β + μ + ((d : ℝ) - 1) / 2) γ /
          Polynomial.jacobiBetaConst ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ) *
        Polynomial.normalizedJacobiNormSq ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n - m) :=
  by rfl

/-- Strict positivity of `solidBasisNormSq d β γ μ m n` for `-(((d : ℝ) + 1) / 2) < β + μ`
and `-1 < γ`. -/
theorem solidBasisNormSq_pos {d : ℕ} {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (m n : ℕ) :
    0 < solidBasisNormSq d β γ μ m n := by
  rw [solidBasisNormSq_def]; have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact mul_pos (div_pos (Polynomial.jacobiBetaConst_pos (by linarith) hγ)
    (Polynomial.jacobiBetaConst_pos (by linarith) hγ))
    (Polynomial.normalizedJacobiNormSq_pos (by linarith) hγ (n - m))

theorem solidBasisNormSq_ne_zero {d : ℕ} {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (m n : ℕ) :
    solidBasisNormSq d β γ μ m n ≠ 0 := (solidBasisNormSq_pos hβμ hγ m n).ne'

@[simp]
theorem solidBasisNormSq_zero {d : ℕ} {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) :
    solidBasisNormSq d β γ μ 0 0 = 1 := by
  rw [solidBasisNormSq_def, Nat.cast_zero, zero_add, Nat.sub_self,
    div_self (Polynomial.jacobiBetaConst_pos (by linarith) hγ).ne',
    Polynomial.normalizedJacobiNormSq_zero (by linarith) hγ, one_mul]

private lemma intervalIntegral_jacobiPair_solid (a : ℝ) (m : ℕ) (γ : ℝ) (k k' : ℕ) :
    ∫ t in (0 : ℝ)..1,
      (Polynomial.jacobiPoly ℝ ((m : ℝ) + a) γ k).eval (1 - 2 * t) *
        (Polynomial.jacobiPoly ℝ ((m : ℝ) + a) γ k').eval (1 - 2 * t) *
        (t ^ a * t ^ ((m : ℝ) / 2) * t ^ ((m : ℝ) / 2)) * (1 - t) ^ γ =
      ∫ t in (0 : ℝ)..1,
        (Polynomial.jacobiPoly ℝ ((m : ℝ) + a) γ k).eval (1 - 2 * t) *
          (Polynomial.jacobiPoly ℝ ((m : ℝ) + a) γ k').eval (1 - 2 * t) *
          t ^ ((m : ℝ) + a) * (1 - t) ^ γ := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with t _ ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  rw [show t ^ a * t ^ ((m : ℝ) / 2) * t ^ ((m : ℝ) / 2) = t ^ ((m : ℝ) + a) by
    rw [← Real.rpow_add ht.1, ← Real.rpow_add ht.1]; congr 1; ring]

/-- Exact weighted inner product between `solidBasisFun d β γ μ m n P` and
`solidBasisFun d β γ μ m' n' P'` (`1 ≤ d`, `-((d + 1) / 2) < β + μ`, `-1 < γ`, `-1 / 2 < μ`). -/
theorem integral_solidBasisFun_mul {d : ℕ} (hd : 1 ≤ d) {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ)
    {m m' n n' : ℕ} (hmn : m ≤ n) (hm'n' : m' ≤ n')
    {P P' : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ UnitBallJacobi.ballOrthogonalSubmodule d μ m)
    (hP' : P' ∈ UnitBallJacobi.ballOrthogonalSubmodule d μ m') :
    ∫ p, solidBasisFun d β γ μ m n P p * solidBasisFun d β γ μ m' n' P' p
        ∂(paraboloidSolidMeasure d β γ μ) =
      if m = m' then
        if n = n' then
          solidBasisNormSq d β γ μ m n *
            ⟪UnitBallJacobi.toBallLp d μ P, UnitBallJacobi.toBallLp d μ P'⟫
        else 0
      else 0 := by
  let _ := hmn; let _ := hm'n'
  change ∫ p, (solidBasisFun d β γ μ m n P * solidBasisFun d β γ μ m' n' P') p
    ∂(paraboloidSolidMeasure d β γ μ) = _
  rw [integral_paraboloidSolidMeasure_continuous hβμ hγ hμ]
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      t ^ (β + μ + ((d : ℝ) - 1) / 2) * (1 - t) ^ γ *
        (∫ y, (solidBasisFun d β γ μ m n P * solidBasisFun d β γ μ m' n' P')
          (paraboloidSolidClamp d y t) ∂(UnitBallJacobi.ballJacobiMeasure d μ)) =
      ((Polynomial.jacobiPoly ℝ ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n - m)).eval
          (1 - 2 * t) *
        (Polynomial.jacobiPoly ℝ ((m' : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n' - m')).eval
          (1 - 2 * t) *
        (t ^ (β + μ + ((d : ℝ) - 1) / 2) * t ^ ((m : ℝ) / 2) * t ^ ((m' : ℝ) / 2)) *
        (1 - t) ^ γ) *
        ∫ y, MvPolynomial.eval y P * MvPolynomial.eval y P'
          ∂(UnitBallJacobi.ballJacobiMeasure d μ) := by
    intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
    rw [UnitBallJacobi.integral_ballJacobiMeasure_eq_closedBall hd hμ]
    have hsp : (∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
          (solidBasisFun d β γ μ m n P * solidBasisFun d β γ μ m' n' P')
            (paraboloidSolidClamp d y t) * UnitBallJacobi.ballJacobiWeight d μ y) =
        ((Polynomial.jacobiPoly ℝ ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n - m)).eval
            (1 - 2 * t) * t ^ ((m : ℝ) / 2) *
          ((Polynomial.jacobiPoly ℝ ((m' : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n' - m')).eval
            (1 - 2 * t) * t ^ ((m' : ℝ) / 2))) *
        ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
          (MvPolynomial.eval y P * MvPolynomial.eval y P') *
            UnitBallJacobi.ballJacobiWeight d μ y := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_closedBall fun y hy ↦ ?_
      simp only [ContinuousMap.mul_apply, paraboloidSolidClamp_of_mem d hy ht,
        solidBasisFun_paraboloidSolidMk hμ hP _ y hy ht,
        solidBasisFun_paraboloidSolidMk hμ hP' _ y hy ht]; ring
    rw [hsp, UnitBallJacobi.integral_ballJacobiMeasure_eq_closedBall hd hμ]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_mul_const]
  split_ifs with hm hnn
  · subst hm
    set α : ℝ := (m : ℝ) + β + μ + ((d : ℝ) - 1) / 2
    have hα : -1 < α := by dsimp [α]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hc_ne := (Polynomial.jacobiBetaConst_pos hα hγ).ne'
    subst hnn
    rw [← UnitBallJacobi.inner_toBallLp_eq_integral hμ, solidBasisNormSq_def]
    have hI_eq : (∫ t in (0 : ℝ)..1, (Polynomial.jacobiPoly ℝ α γ (n - m)).eval (1 - 2 * t) *
          (Polynomial.jacobiPoly ℝ α γ (n - m)).eval (1 - 2 * t) *
          (t ^ (β + μ + ((d : ℝ) - 1) / 2) * t ^ ((m : ℝ) / 2) * t ^ ((m : ℝ) / 2)) *
          (1 - t) ^ γ) =
        ∫ t in (0 : ℝ)..1, (Polynomial.jacobiPoly ℝ α γ (n - m)).eval (1 - 2 * t) *
          (Polynomial.jacobiPoly ℝ α γ (n - m)).eval (1 - 2 * t) * t ^ α * (1 - t) ^ γ := by
      simpa only [show (m : ℝ) + (β + μ + ((d : ℝ) - 1) / 2) = α by dsimp [α]; ring] using
        intervalIntegral_jacobiPair_solid (β + μ + ((d : ℝ) - 1) / 2) m γ (n - m) (n - m)
    have hj := Polynomial.jacobiBetaConst_mul_integral_jacobiPoly_one_sub_two_mul hα hγ
      (n - m) (n - m)
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at hj
    have hI : (∫ t in (0 : ℝ)..1, (Polynomial.jacobiPoly ℝ α γ (n - m)).eval (1 - 2 * t) *
          (Polynomial.jacobiPoly ℝ α γ (n - m)).eval (1 - 2 * t) * t ^ α * (1 - t) ^ γ) =
        Polynomial.normalizedJacobiNormSq α γ (n - m) / Polynomial.jacobiBetaConst α γ := by
      rw [eq_div_iff hc_ne, mul_comm]; exact hj
    rw [show (m : ℝ) + β + μ + ((d : ℝ) - 1) / 2 = α from rfl, hI_eq, hI]
    field_simp [hc_ne]
  · subst hm
    set α : ℝ := (m : ℝ) + β + μ + ((d : ℝ) - 1) / 2
    have hα : -1 < α := by dsimp [α]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hc_ne := (Polynomial.jacobiBetaConst_pos hα hγ).ne'
    have hj := Polynomial.jacobiBetaConst_mul_integral_jacobiPoly_one_sub_two_mul hα hγ
      (n - m) (n' - m)
    rw [ite_eq_right_iff.mpr (fun hsub ↦ (hnn (by omega)).elim)] at hj
    have hI_eq : (∫ t in (0 : ℝ)..1, (Polynomial.jacobiPoly ℝ α γ (n - m)).eval (1 - 2 * t) *
          (Polynomial.jacobiPoly ℝ α γ (n' - m)).eval (1 - 2 * t) *
          (t ^ (β + μ + ((d : ℝ) - 1) / 2) * t ^ ((m : ℝ) / 2) * t ^ ((m : ℝ) / 2)) *
          (1 - t) ^ γ) =
        ∫ t in (0 : ℝ)..1, (Polynomial.jacobiPoly ℝ α γ (n - m)).eval (1 - 2 * t) *
          (Polynomial.jacobiPoly ℝ α γ (n' - m)).eval (1 - 2 * t) * t ^ α * (1 - t) ^ γ := by
      simpa only [show (m : ℝ) + (β + μ + ((d : ℝ) - 1) / 2) = α by dsimp [α]; ring] using
        intervalIntegral_jacobiPair_solid (β + μ + ((d : ℝ) - 1) / 2) m γ (n - m) (n' - m)
    rw [hI_eq, (mul_eq_zero.mp hj).resolve_left hc_ne, zero_mul, mul_zero]
  · rw [UnitBallJacobi.integral_eval_mul_eq_zero_of_ne hμ hm hP hP', mul_zero, mul_zero]

private lemma paraboloidBallLift_sum {d : ℕ} {ι : Type*} (m : ℕ) (s : Finset ι)
    (f : ι → MvPolynomial (Fin d) ℝ) :
    UnitBallJacobi.paraboloidBallLift (∑ l ∈ s, f l) m =
      ∑ l ∈ s, UnitBallJacobi.paraboloidBallLift (f l) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp_rw [Finset.sum_insert ha, UnitBallJacobi.paraboloidBallLift_add, ih]

private lemma span_solidBasisFun_eq_solidPolyLeSubmodule {d : ℕ} {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ)
    {ι : ℕ → Type*} [∀ m, Fintype (ι m)]
    (b : ∀ m, OrthonormalBasis (ι m) ℝ (UnitBallJacobi.ballOrthogonalLpSubmodule d μ m))
    (n : ℕ) :
    Submodule.span ℝ (Set.range fun idx : Σ k : Fin (n + 1), Σ m : Fin (k.1 + 1), ι m.1 ↦
      solidBasisFun d β γ μ idx.2.1.1 idx.1.1
        (((UnitBallJacobi.ballOrthogonalEquivLp hμ idx.2.1.1).symm
          (b idx.2.1.1 idx.2.2) : UnitBallJacobi.ballOrthogonalSubmodule d μ idx.2.1.1) :
          MvPolynomial (Fin d) ℝ)) =
      solidPolyLeSubmodule d n := by
  classical
  set S : Submodule ℝ C(paraboloidSolid d, ℝ) := Submodule.span ℝ _
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨⟨⟨k, hkn⟩, ⟨m, hmk⟩, l⟩, rfl⟩
    exact solidPolyLeSubmodule_mono (Nat.lt_succ_iff.mp hkn)
      (solidBasisFun_mem_solidPolyLeSubmodule d β γ μ (Nat.lt_succ_iff.mp hmk) _)
  · have hlift_mem : ∀ (m e : ℕ), m + e ≤ n →
        ∀ P ∈ UnitBallJacobi.ballOrthogonalSubmodule d μ m,
          solidPolyEval d
            (MvPolynomial.X (Sum.inr ()) ^ e * UnitBallJacobi.paraboloidBallLift P m) ∈ S := by
      intro m e hme P hP
      let pLp := UnitBallJacobi.ballOrthogonalEquivLp hμ m ⟨P, hP⟩
      let cl : ι m → ℝ := fun l ↦ ⟪b m l, pLp⟫
      let Pl : ι m → MvPolynomial (Fin d) ℝ := fun l ↦
        ((UnitBallJacobi.ballOrthogonalEquivLp hμ m).symm (b m l) :
          UnitBallJacobi.ballOrthogonalSubmodule d μ m)
      have hP_exp : P = ∑ l : ι m, cl l • Pl l := by
        have h1 := congrArg (UnitBallJacobi.ballOrthogonalEquivLp hμ m).symm ((b m).sum_repr' pLp)
        rw [LinearEquiv.symm_apply_apply, map_sum] at h1
        have h2 := congrArg (fun Z : UnitBallJacobi.ballOrthogonalSubmodule d μ m ↦
          (Z : MvPolynomial (Fin d) ℝ)) h1
        rw [Submodule.coe_sum] at h2
        have h3 : P = ∑ l : ι m,
            (((UnitBallJacobi.ballOrthogonalEquivLp hμ m).symm (cl l • b m l) :
              UnitBallJacobi.ballOrthogonalSubmodule d μ m) : MvPolynomial (Fin d) ℝ) :=
          h2.symm
        rw [h3]; refine Finset.sum_congr rfl fun l _ ↦ by rw [map_smul]; rfl
      have hLift_exp : UnitBallJacobi.paraboloidBallLift P m =
          ∑ l : ι m, cl l • UnitBallJacobi.paraboloidBallLift (Pl l) m := by
        conv_lhs => rw [hP_exp]
        rw [paraboloidBallLift_sum]
        exact Finset.sum_congr rfl fun l _ ↦ UnitBallJacobi.paraboloidBallLift_smul _ _ _
      set α : ℝ := (m : ℝ) + β + μ + ((d : ℝ) - 1) / 2
      have hα : -1 < α := by dsimp [α]; linarith [Nat.cast_nonneg (α := ℝ) m]
      let q : ℝ[X] := (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)) ^ e
      have hq_deg : q.degree < ((e + 1 : ℕ) : WithBot ℕ) := by
        refine lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr ?_)
        refine Nat.lt_succ_of_le (Polynomial.natDegree_pow_le.trans ?_)
        have h1 : (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)).natDegree ≤ 1 :=
          Polynomial.natDegree_mul_le.trans (by
            rw [Polynomial.natDegree_C, zero_add]
            exact (Polynomial.natDegree_sub_le _ _).trans (by simp))
        simpa using Nat.mul_le_mul_left e h1
      have hq_jac := Polynomial.poly_eq_sum_jacobiPoly hα hγ (e + 1) hq_deg
      let cu : Fin (e + 1) → ℝ := fun u ↦ (Polynomial.jacobiNormSq α γ u)⁻¹ *
        ∫ x in (-1 : ℝ)..1, Polynomial.jacobiWeight α γ x * q.eval x *
          (Polynomial.jacobiPoly ℝ α γ u).eval x
      have hq_lift : solidLiftTimePoly d q = MvPolynomial.X (Sum.inr ()) ^ e := by
        dsimp only [q, solidLiftTimePoly]
        rw [map_pow, map_mul, Polynomial.aeval_C, map_sub, Polynomial.aeval_one,
          Polynomial.aeval_X, MvPolynomial.algebraMap_eq, sub_sub_cancel, ← mul_assoc,
          ← MvPolynomial.C_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, map_one, one_mul]
      have hte_exp : MvPolynomial.X (Sum.inr ()) ^ e =
          ∑ u : Fin (e + 1), MvPolynomial.C (cu u) *
            solidLiftTimePoly d (Polynomial.jacobiPoly ℝ α γ u) := by
        rw [← hq_lift]; conv_lhs => rw [hq_jac]
        rw [map_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [map_mul, solidLiftTimePoly, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
      have hprod_poly : MvPolynomial.X (Sum.inr ()) ^ e * UnitBallJacobi.paraboloidBallLift P m =
          ∑ u : Fin (e + 1), ∑ l : ι m,
            (cu u * cl l) • solidBasisPoly d β γ μ m (m + u.1) (Pl l) := by
        rw [hte_exp, hLift_exp, Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [solidBasisPoly, Nat.add_sub_cancel_left]; dsimp only [α]
        rw [← MvPolynomial.smul_eq_C_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [hprod_poly, map_sum]; refine Submodule.sum_mem _ fun u _ ↦ ?_
      rw [map_sum]; refine Submodule.sum_mem _ fun l _ ↦ ?_
      rw [map_smul]; refine Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span
        ⟨⟨⟨m + u.1, by have := u.2; omega⟩,
            ⟨m, (Nat.le_add_right _ _).trans_lt (Nat.lt_succ_self _)⟩, l⟩, rfl⟩
    have hmon_mem : ∀ r : ℕ, ∀ e : ℕ, r + e ≤ n →
        ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ r →
          solidPolyEval d
            (MvPolynomial.X (Sum.inr ()) ^ e * MvPolynomial.rename Sum.inl Q) ∈ S := by
      intro r
      induction r using Nat.strongRecOn with
      | ind r ih =>
        intro e hre Q hQr
        let T : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
          S.comap ((LinearMap.mulLeft ℝ (solidPolyEval d (MvPolynomial.X (Sum.inr ()) ^ e))).comp
            ((solidPolyEval d).toLinearMap.comp (MvPolynomial.rename Sum.inl).toLinearMap))
        suffices hle : UnitBallJacobi.polyLeSubmodule d r ≤ T from
          by simpa [T, map_mul] using hle (UnitBallJacobi.mem_polyLeSubmodule.mpr hQr)
        rw [UnitBallJacobi.polyLeSubmodule_eq_biSup_ballOrthogonalSubmodule hμ r]
        refine iSup₂_le fun m hmr P hP ↦ ?_
        change solidPolyEval d (MvPolynomial.X (Sum.inr ()) ^ e) *
          solidPolyEval d (MvPolynomial.rename Sum.inl P) ∈ S
        rw [← map_mul]
        rcases lt_or_eq_of_le hmr with hlt | hmr_eq
        · exact ih m hlt e (by omega) P
            (UnitBallJacobi.mem_polyLeSubmodule.mp
              (UnitBallJacobi.ballOrthogonalSubmodule_le_polyLeSubmodule d μ m hP))
        · subst hmr_eq
          have hP_deg : P.totalDegree ≤ m :=
            UnitBallJacobi.mem_polyLeSubmodule.mp
              (UnitBallJacobi.ballOrthogonalSubmodule_le_polyLeSubmodule d μ m hP)
          have hlift_split : UnitBallJacobi.paraboloidBallLift P m =
              MvPolynomial.rename Sum.inl (MvPolynomial.homogeneousComponent m P) +
                ∑ k ∈ (Finset.range m).filter (fun k ↦ Even (m - k)),
                  MvPolynomial.rename Sum.inl (MvPolynomial.homogeneousComponent k P) *
                    MvPolynomial.X (Sum.inr ()) ^ ((m - k) / 2) := by
            rw [UnitBallJacobi.paraboloidBallLift_def, Finset.sum_filter,
              Finset.sum_range_succ_comm,
              ite_eq_left_iff.mpr (fun h ↦ (h (by simp : Even (m - m))).elim),
              Nat.sub_self, Nat.zero_div, pow_zero, mul_one, Finset.sum_filter]
          have hP_split : MvPolynomial.rename Sum.inl P =
              UnitBallJacobi.paraboloidBallLift P m +
                MvPolynomial.rename Sum.inl (P - MvPolynomial.homogeneousComponent m P) -
                ∑ k ∈ (Finset.range m).filter (fun k ↦ Even (m - k)),
                  MvPolynomial.rename Sum.inl (MvPolynomial.homogeneousComponent k P) *
                    MvPolynomial.X (Sum.inr ()) ^ ((m - k) / 2) := by
            rw [hlift_split, add_assoc]
            conv_rhs => rw [add_comm (∑ k ∈ _, _), ← add_assoc, ← map_add, add_sub_cancel,
              add_sub_cancel_right]
          have hmul_split : MvPolynomial.X (Sum.inr ()) ^ e * MvPolynomial.rename Sum.inl P =
              MvPolynomial.X (Sum.inr ()) ^ e * UnitBallJacobi.paraboloidBallLift P m +
                MvPolynomial.X (Sum.inr ()) ^ e *
                  MvPolynomial.rename Sum.inl (P - MvPolynomial.homogeneousComponent m P) -
                ∑ k ∈ (Finset.range m).filter (fun k ↦ Even (m - k)),
                  MvPolynomial.X (Sum.inr ()) ^ (e + (m - k) / 2) *
                    MvPolynomial.rename Sum.inl (MvPolynomial.homogeneousComponent k P) := by
            conv_lhs => rw [hP_split]
            rw [mul_sub, mul_add, Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]; ring
          rw [hmul_split, map_sub, map_add, map_sum]
          refine sub_mem (add_mem (hlift_mem m e hre P hP) ?_) (Submodule.sum_mem _ fun k hk ↦ ?_)
          · rcases eq_or_ne m 0 with rfl | hm0
            · rw [Nat.le_zero, MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hP_deg
              rw [hP_deg]; simp
            · have hrem_deg :
                  (P - MvPolynomial.homogeneousComponent m P).totalDegree ≤ m - 1 := by
                have hsum : P = ∑ j ∈ Finset.range (m + 1),
                    MvPolynomial.homogeneousComponent j P := by
                  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
                  exact Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hP_deg 1))
                    fun j _ hj ↦ MvPolynomial.homogeneousComponent_eq_zero j P
                      (by simp only [Finset.mem_range, not_lt] at hj; omega)
                have hdiff : P - MvPolynomial.homogeneousComponent m P =
                    ∑ j ∈ Finset.range m, MvPolynomial.homogeneousComponent j P := by
                  conv_lhs => rw [hsum, Finset.sum_range_succ, map_add,
                    MvPolynomial.homogeneousComponent_of_mem
                      (MvPolynomial.homogeneousComponent_isHomogeneous m P),
                    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, map_sum]
                  have h0 : ∑ j ∈ Finset.range m, MvPolynomial.homogeneousComponent m
                      (MvPolynomial.homogeneousComponent j P) = 0 :=
                    Finset.sum_eq_zero fun j hj ↦ by
                      rw [Finset.mem_range] at hj
                      rw [MvPolynomial.homogeneousComponent_of_mem
                        (MvPolynomial.homogeneousComponent_isHomogeneous j P),
                        ite_eq_right_iff.mpr fun h ↦ absurd h hj.ne']
                  rw [h0, zero_add, add_sub_cancel_right]
                rw [hdiff]; refine MvPolynomial.totalDegree_finsetSum_le fun j hj ↦ ?_
                rw [Finset.mem_range] at hj
                by_cases h0 : MvPolynomial.homogeneousComponent j P = 0
                · simp [h0]
                · exact ((MvPolynomial.homogeneousComponent_isHomogeneous j P).totalDegree
                    h0).le.trans (by omega)
              exact ih (m - 1) (by omega) e (by omega) _ hrem_deg
          · rw [Finset.mem_filter, Finset.mem_range] at hk
            have hk_deg : (MvPolynomial.homogeneousComponent k P).totalDegree ≤ k := by
              by_cases h0 : MvPolynomial.homogeneousComponent k P = 0
              · simp [h0]
              · exact ((MvPolynomial.homogeneousComponent_isHomogeneous k P).totalDegree h0).le
            exact ih k hk.1 (e + (m - k) / 2) (by omega) _ hk_deg
    rintro f hf; obtain ⟨P, hPn, rfl⟩ := mem_solidPolyLeSubmodule_iff.mp hf
    rw [P.as_sum, map_sum]; refine Submodule.sum_mem _ fun s hs ↦ ?_
    have hs_deg : (s.sum fun _ e ↦ e) ≤ n := (MvPolynomial.le_totalDegree hs).trans hPn
    let sx : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ s (Sum.inl i)
    let k : ℕ := s (Sum.inr ())
    have hsx_apply : ∀ i : Fin d, sx i = s (Sum.inl i) := fun _ ↦ rfl
    have hsum_eq : (sx.sum fun _ e ↦ e) + k = s.sum fun _ e ↦ e := by
      have h1 : (sx.sum fun _ e ↦ e) = ∑ i : Fin d, sx i :=
        Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ rfl)
      have h2 : (s.sum fun _ e ↦ e) = ∑ x : Fin d ⊕ Unit, s x :=
        Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ rfl)
      rw [h1, h2, Fintype.sum_sum_type, show (∑ u : Unit, s (Sum.inr u)) = k by simp [k]]
      simp [hsx_apply]
    have hmon_eq : solidPolyEval d (MvPolynomial.monomial s (P.coeff s)) =
        P.coeff s • solidPolyEval d
          (MvPolynomial.X (Sum.inr ()) ^ k * MvPolynomial.rename Sum.inl
            (MvPolynomial.monomial sx 1)) := by
      ext p
      simp only [ContinuousMap.smul_apply, smul_eq_mul, map_mul, map_pow, ContinuousMap.mul_apply,
        ContinuousMap.pow_apply, solidPolyEval_apply, MvPolynomial.eval_monomial]
      have hx_inr : MvPolynomial.eval (Sum.elim (fun i ↦ p.1.1 i) (fun (_ : Unit) ↦ p.1.2))
          (MvPolynomial.X (Sum.inr ()) : MvPolynomial (Fin d ⊕ Unit) ℝ) = p.1.2 := by simp
      have hren : MvPolynomial.eval (Sum.elim (fun i ↦ p.1.1 i) (fun (_ : Unit) ↦ p.1.2))
          (MvPolynomial.rename (Sum.inl : Fin d → Fin d ⊕ Unit)
            (MvPolynomial.monomial sx (1 : ℝ))) =
          sx.prod fun i e ↦ p.1.1 i ^ e := by
        rw [MvPolynomial.eval_rename, MvPolynomial.eval_monomial, one_mul]; rfl
      rw [hx_inr, hren, mul_comm (p.1.2 ^ k)]; congr 1
      simp only [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type,
        Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton, Sum.elim_inl,
        Sum.elim_inr, hsx_apply, k]
    rw [hmon_eq]
    exact Submodule.smul_mem _ _ (hmon_mem (sx.sum fun _ e ↦ e) k (by omega) _
      (MvPolynomial.totalDegree_monomial_le sx (1 : ℝ)))

/-- Every `solidBasisFun d β γ μ m n P` (`1 ≤ d`, `m ≤ n`, `P ∈ ballOrthogonalSubmodule d μ m`)
belongs to `solidOrthSubmodule d β γ μ n`. -/
theorem solidBasisFun_mem_solidOrthSubmodule {d : ℕ} (hd : 1 ≤ d) {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ)
    {m n : ℕ} (hmn : m ≤ n) {P : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ UnitBallJacobi.ballOrthogonalSubmodule d μ m) :
    solidBasisFun d β γ μ m n P ∈ solidOrthSubmodule d β γ μ n := by
  have : IsProbabilityMeasure (paraboloidSolidMeasure d β γ μ) :=
    isProbabilityMeasure_paraboloidSolidMeasure hβμ hγ hμ
  refine (mem_solidOrthSubmodule_iff hβμ hγ hμ).mpr
    ⟨solidBasisFun_mem_solidPolyLeSubmodule d β γ μ hmn P, fun r hrn ↦ ?_⟩
  let b := fun k ↦ stdOrthonormalBasis ℝ (UnitBallJacobi.ballOrthogonalLpSubmodule d μ k)
  rw [← span_solidBasisFun_eq_solidPolyLeSubmodule hβμ hγ hμ b r]
  intro g hg
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨⟨⟨k, hkr⟩, ⟨m', hm'k⟩, l⟩, rfl⟩
    have hPl := ((UnitBallJacobi.ballOrthogonalEquivLp hμ m').symm (b m' l)).2
    rw [integral_solidBasisFun_mul hd hβμ hγ hμ hmn (Nat.lt_succ_iff.mp hm'k) hP hPl]
    split_ifs with hm hnk <;> first | omega | rfl
  · simp
  · intro f₁ f₂ _ _ ih₁ ih₂
    have hadd : (fun p ↦ solidBasisFun d β γ μ m n P p * (f₁ + f₂) p) =
        fun p ↦ (solidBasisFun d β γ μ m n P * f₁) p + (solidBasisFun d β γ μ m n P * f₂) p := by
      ext p; simp [mul_add]
    rw [hadd, integral_add
      ((solidBasisFun d β γ μ m n P * f₁).continuous.integrable_of_hasCompactSupport
        (.of_compactSpace _))
      ((solidBasisFun d β γ μ m n P * f₂).continuous.integrable_of_hasCompactSupport
        (.of_compactSpace _))]
    change (∫ p, solidBasisFun d β γ μ m n P p * f₁ p ∂paraboloidSolidMeasure d β γ μ) +
      (∫ p, solidBasisFun d β γ μ m n P p * f₂ p ∂paraboloidSolidMeasure d β γ μ) = 0
    rw [ih₁, ih₂, add_zero]
  · intro c f _ ih
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul, ih,
      mul_zero]

/-- Orthogonal decomposition of `solidPolyLeSubmodule d n` into exact-degree subspaces
`solidOrthSubmodule d β γ μ k` (`k ≤ n`). -/
theorem solidPolyLeSubmodule_eq_biSup_solidOrthSubmodule {d : ℕ} (hd : 1 ≤ d) {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ) (n : ℕ) :
    solidPolyLeSubmodule d n = ⨆ (k : ℕ) (_ : k ≤ n), solidOrthSubmodule d β γ μ k := by
  refine le_antisymm ?_ (iSup_le fun k ↦ iSup_le fun hkn ↦
    (solidOrthSubmodule_le_solidPolyLeSubmodule d β γ μ k).trans (solidPolyLeSubmodule_mono hkn))
  let b := fun m ↦ stdOrthonormalBasis ℝ (UnitBallJacobi.ballOrthogonalLpSubmodule d μ m)
  rw [← span_solidBasisFun_eq_solidPolyLeSubmodule hβμ hγ hμ b n, Submodule.span_le]
  rintro _ ⟨⟨⟨k, hkn⟩, ⟨m, hmk⟩, l⟩, rfl⟩
  have hPl := ((UnitBallJacobi.ballOrthogonalEquivLp hμ m).symm (b m l)).2
  exact Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem (Nat.lt_succ_iff.mp hkn)
    (solidBasisFun_mem_solidOrthSubmodule hd hβμ hγ hμ (Nat.lt_succ_iff.mp hmk) hPl))

private lemma pairwise_integral_solidBasisLe {d : ℕ} (hd : 1 ≤ d) {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ)
    {ι : ℕ → Type*} [∀ m, Fintype (ι m)] [∀ m, DecidableEq (ι m)]
    (b : ∀ m, OrthonormalBasis (ι m) ℝ (UnitBallJacobi.ballOrthogonalLpSubmodule d μ m))
    (n : ℕ) (i j : Σ k : Fin (n + 1), Σ m : Fin (k.1 + 1), ι m.1) :
    ∫ p, solidBasisFun d β γ μ i.2.1.1 i.1.1
          (((UnitBallJacobi.ballOrthogonalEquivLp hμ i.2.1.1).symm
            (b i.2.1.1 i.2.2) : UnitBallJacobi.ballOrthogonalSubmodule d μ i.2.1.1) :
            MvPolynomial (Fin d) ℝ) p *
        solidBasisFun d β γ μ j.2.1.1 j.1.1
          (((UnitBallJacobi.ballOrthogonalEquivLp hμ j.2.1.1).symm
            (b j.2.1.1 j.2.2) : UnitBallJacobi.ballOrthogonalSubmodule d μ j.2.1.1) :
            MvPolynomial (Fin d) ℝ) p
        ∂(paraboloidSolidMeasure d β γ μ) =
      if i = j then solidBasisNormSq d β γ μ i.2.1.1 i.1.1 else 0 := by
  rcases i with ⟨⟨k₁, hk₁⟩, ⟨m₁, hm₁⟩, l₁⟩
  rcases j with ⟨⟨k₂, hk₂⟩, ⟨m₂, hm₂⟩, l₂⟩
  have hP₁ := ((UnitBallJacobi.ballOrthogonalEquivLp hμ m₁).symm (b m₁ l₁)).2
  have hP₂ := ((UnitBallJacobi.ballOrthogonalEquivLp hμ m₂).symm (b m₂ l₂)).2
  rw [integral_solidBasisFun_mul hd hβμ hγ hμ
    (Nat.lt_succ_iff.mp hm₁) (Nat.lt_succ_iff.mp hm₂) hP₁ hP₂]
  by_cases hmeq : m₁ = m₂
  · subst hmeq
    by_cases hkeq : k₁ = k₂
    · subst hkeq
      by_cases hleq : l₁ = l₂
      · subst hleq
        have hne : (⟨⟨k₁, hk₁⟩, ⟨m₁, hm₁⟩, l₁⟩ :
            Σ k : Fin (n + 1), Σ m : Fin (k.1 + 1), ι m.1) = ⟨⟨k₁, hk₂⟩, ⟨m₁, hm₂⟩, l₁⟩ := rfl
        have hin : ‖UnitBallJacobi.toBallLp d μ
              (((UnitBallJacobi.ballOrthogonalEquivLp hμ m₁).symm (b m₁ l₁) :
                UnitBallJacobi.ballOrthogonalSubmodule d μ m₁) : MvPolynomial (Fin d) ℝ)‖ ^ 2 =
            1 := by
          simp only [← UnitBallJacobi.coe_ballOrthogonalEquivLp_apply hμ m₁,
            LinearEquiv.apply_symm_apply]
          rw [← real_inner_self_eq_norm_sq, ← Submodule.coe_inner, real_inner_self_eq_norm_sq,
            (b m₁).orthonormal.1 l₁, one_pow]
        simp [hne, hin]
      · have hne : (⟨⟨k₁, hk₁⟩, ⟨m₁, hm₁⟩, l₁⟩ :
            Σ k : Fin (n + 1), Σ m : Fin (k.1 + 1), ι m.1) ≠ ⟨⟨k₁, hk₂⟩, ⟨m₁, hm₂⟩, l₂⟩ := by
          intro h; simp only [Sigma.mk.inj_iff, true_and, heq_eq_eq] at h; exact hleq h
        have hin : ⟪UnitBallJacobi.toBallLp d μ
              (((UnitBallJacobi.ballOrthogonalEquivLp hμ m₁).symm (b m₁ l₁) :
                UnitBallJacobi.ballOrthogonalSubmodule d μ m₁) : MvPolynomial (Fin d) ℝ),
              UnitBallJacobi.toBallLp d μ
              (((UnitBallJacobi.ballOrthogonalEquivLp hμ m₁).symm (b m₁ l₂) :
                UnitBallJacobi.ballOrthogonalSubmodule d μ m₁) : MvPolynomial (Fin d) ℝ)⟫ = 0 := by
          simp only [← UnitBallJacobi.coe_ballOrthogonalEquivLp_apply hμ m₁,
            LinearEquiv.apply_symm_apply]
          rw [← Submodule.coe_inner, (b m₁).orthonormal.2 hleq]
        simp [hne, hin]
    · have hne : (⟨⟨k₁, hk₁⟩, ⟨m₁, hm₁⟩, l₁⟩ :
          Σ k : Fin (n + 1), Σ m : Fin (k.1 + 1), ι m.1) ≠ ⟨⟨k₂, hk₂⟩, ⟨m₁, hm₂⟩, l₂⟩ := by
        intro h; simp only [Sigma.mk.inj_iff] at h; exact hkeq (Fin.ext_iff.mp h.1)
      simp [hkeq, hne]
  · have hne : (⟨⟨k₁, hk₁⟩, ⟨m₁, hm₁⟩, l₁⟩ :
        Σ k : Fin (n + 1), Σ m : Fin (k.1 + 1), ι m.1) ≠ ⟨⟨k₂, hk₂⟩, ⟨m₂, hm₂⟩, l₂⟩ := by
      intro h; rcases h with ⟨⟩; exact hmeq rfl
    simp [hmeq, hne]

/-- **Proposition 4.1**: Orthogonal basis `{Q_{m, k}^n : 0 ≤ m ≤ n, k}` of
`solidOrthSubmodule d β γ μ n` constructed from any family `b` of unit-ball orthonormal bases. -/
def solidOrthBasis {d : ℕ} (hd : 1 ≤ d) {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ)
    {ι : ℕ → Type*} [∀ m, Fintype (ι m)]
    (b : ∀ m, OrthonormalBasis (ι m) ℝ (UnitBallJacobi.ballOrthogonalLpSubmodule d μ m))
    (n : ℕ) : Module.Basis (Σ m : Fin (n + 1), ι m.1) ℝ (solidOrthSubmodule d β γ μ n) := by
  classical
  have : IsProbabilityMeasure (paraboloidSolidMeasure d β γ μ) :=
    isProbabilityMeasure_paraboloidSolidMeasure hβμ hγ hμ
  let v : (Σ m : Fin (n + 1), ι m.1) → solidOrthSubmodule d β γ μ n := fun idx ↦
    ⟨solidBasisFun d β γ μ idx.1.1 n
        (((UnitBallJacobi.ballOrthogonalEquivLp hμ idx.1.1).symm
          (b idx.1.1 idx.2) : UnitBallJacobi.ballOrthogonalSubmodule d μ idx.1.1) :
          MvPolynomial (Fin d) ℝ),
      solidBasisFun_mem_solidOrthSubmodule hd hβμ hγ hμ (Nat.lt_succ_iff.mp idx.1.2)
        ((UnitBallJacobi.ballOrthogonalEquivLp hμ idx.1.1).symm (b idx.1.1 idx.2)).2⟩
  let e : (Σ k : Fin (n + 1), Σ m : Fin (k.1 + 1), ι m.1) → C(paraboloidSolid d, ℝ) :=
    fun idx ↦ solidBasisFun d β γ μ idx.2.1.1 idx.1.1
      (((UnitBallJacobi.ballOrthogonalEquivLp hμ idx.2.1.1).symm
        (b idx.2.1.1 idx.2.2) : UnitBallJacobi.ballOrthogonalSubmodule d μ idx.2.1.1) :
        MvPolynomial (Fin d) ℝ)
  refine Module.Basis.mk (v := v) ?_ ?_
  · rw [Fintype.linearIndependent_iff]; intro c hc i
    have hval := congrArg (fun x : solidOrthSubmodule d β γ μ n ↦
      (x : C(paraboloidSolid d, ℝ))) hc
    have hint : ∫ p, (∑ j, c j • (v j : C(paraboloidSolid d, ℝ))) p *
        (v i : C(paraboloidSolid d, ℝ)) p ∂(paraboloidSolidMeasure d β γ μ) = 0 := by
      have hsum_coe : (∑ j, c j • (v j : C(paraboloidSolid d, ℝ))) =
          ((∑ j, c j • v j : solidOrthSubmodule d β γ μ n) : C(paraboloidSolid d, ℝ)) := by simp
      rw [hsum_coe, hval]; simp
    have hsum_fn : (fun p ↦ (∑ j, c j • (v j : C(paraboloidSolid d, ℝ))) p *
        (v i : C(paraboloidSolid d, ℝ)) p) =
        fun p ↦ ∑ j, c j * ((v j : C(paraboloidSolid d, ℝ)) *
          (v i : C(paraboloidSolid d, ℝ))) p := by
      ext p; simp [Finset.sum_mul, mul_assoc]
    rw [hsum_fn, integral_finsetSum (f := fun j p ↦ c j * ((v j : C(paraboloidSolid d, ℝ)) *
        (v i : C(paraboloidSolid d, ℝ))) p) _ fun j _ ↦
      (((v j : C(paraboloidSolid d, ℝ)) * (v i : C(paraboloidSolid d, ℝ))).continuous
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul (c j)] at hint
    have hv_ij : ∀ j, ∫ p, (v j : C(_, ℝ)) p * (v i : C(_, ℝ)) p
        ∂(paraboloidSolidMeasure d β γ μ) =
        if j = i then solidBasisNormSq d β γ μ j.1.1 n else 0 := fun j ↦ by
      simpa [v, e, Sigma.mk.inj_iff] using
        pairwise_integral_solidBasisLe hd hβμ hγ hμ b n ⟨⟨n, Nat.lt_succ_self n⟩, j⟩
          ⟨⟨n, Nat.lt_succ_self n⟩, i⟩
    simp_rw [integral_const_mul] at hint
    change (∑ j, c j * ∫ p, (v j : C(_, ℝ)) p * (v i : C(_, ℝ)) p
      ∂paraboloidSolidMeasure d β γ μ) = 0 at hint
    simp_rw [hv_ij, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hint
    exact (mul_eq_zero.mp hint).resolve_right (solidBasisNormSq_ne_zero hβμ hγ i.1.1 n)
  · rintro ⟨f, hf⟩ -
    obtain ⟨hf_le, hf_orth⟩ := (mem_solidOrthSubmodule_iff hβμ hγ hμ).mp hf
    rw [← span_solidBasisFun_eq_solidPolyLeSubmodule hβμ hγ hμ b n,
      Submodule.mem_span_range_iff_exists_fun] at hf_le
    obtain ⟨c, hc⟩ := hf_le
    have hc_lt : ∀ idx : Σ k : Fin (n + 1), Σ m : Fin (k.1 + 1), ι m.1,
        idx.1.1 < n → c idx = 0 := by
      intro idx hlt
      have he_mem : e idx ∈ solidPolyLeSubmodule d idx.1.1 :=
        solidBasisFun_mem_solidPolyLeSubmodule d β γ μ (Nat.lt_succ_iff.mp idx.2.1.2) _
      have h0 := hf_orth idx.1.1 hlt (e idx) he_mem
      rw [← hc] at h0
      have hsum_fn : (fun p ↦ (∑ j, c j • e j) p * e idx p) =
          fun p ↦ ∑ j, c j * (e j * e idx) p := by
        ext p; simp [Finset.sum_mul, mul_assoc]
      rw [hsum_fn, integral_finsetSum (f := fun j p ↦ c j * (e j * e idx) p) _ fun j _ ↦
        (((e j * e idx).continuous).integrable_of_hasCompactSupport
          (.of_compactSpace _)).const_mul (c j)] at h0
      simp_rw [integral_const_mul] at h0
      change (∑ j, c j * ∫ p, e j p * e idx p ∂paraboloidSolidMeasure d β γ μ) = 0 at h0
      have hpw : ∀ j, ∫ p, e j p * e idx p ∂paraboloidSolidMeasure d β γ μ =
          if j = idx then solidBasisNormSq d β γ μ j.2.1.1 j.1.1 else 0 :=
        fun j ↦ pairwise_integral_solidBasisLe hd hβμ hγ hμ b n j idx
      simp_rw [hpw, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
      exact (mul_eq_zero.mp h0).resolve_right (solidBasisNormSq_ne_zero hβμ hγ _ _)
    have hf_top : (⟨f, hf⟩ : solidOrthSubmodule d β γ μ n) =
        ∑ j : Σ m : Fin (n + 1), ι m.1, c ⟨⟨n, Nat.lt_succ_self n⟩, j⟩ • v j := by
      ext1; rw [Submodule.coe_sum]
      calc f = ∑ j, c j • e j := hc.symm
        _ = ∑ j : Σ m : Fin (n + 1), ι m.1, c ⟨⟨n, Nat.lt_succ_self n⟩, j⟩ •
            (v j : C(paraboloidSolid d, ℝ)) := by
          have hsig : ∑ j, c j • e j =
              ∑ k : Fin (n + 1), ∑ y : Σ m : Fin (k.1 + 1), ι m.1, c ⟨k, y⟩ • e ⟨k, y⟩ :=
            Fintype.sum_sigma (f := fun j ↦ c j • e j)
          rw [hsig]
          trans ∑ y : Σ m : Fin ((⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).1 + 1), ι m.1,
              c ⟨⟨n, Nat.lt_succ_self n⟩, y⟩ • e ⟨⟨n, Nat.lt_succ_self n⟩, y⟩
          · exact Finset.sum_eq_single_of_mem (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))
              (Finset.mem_univ _) fun k _ hkn ↦ Finset.sum_eq_zero fun y _ ↦ by
                rw [hc_lt ⟨k, y⟩ (lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2)
                  (fun hk ↦ hkn (Fin.ext hk))), zero_smul]
          · rfl
    rw [hf_top]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

@[simp]
theorem coe_solidOrthBasis_apply {d : ℕ} (hd : 1 ≤ d) {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ)
    {ι : ℕ → Type*} [∀ m, Fintype (ι m)]
    (b : ∀ m, OrthonormalBasis (ι m) ℝ (UnitBallJacobi.ballOrthogonalLpSubmodule d μ m))
    (n : ℕ) (idx : Σ m : Fin (n + 1), ι m.1) :
    ((solidOrthBasis hd hβμ hγ hμ b n idx : solidOrthSubmodule d β γ μ n) :
        C(paraboloidSolid d, ℝ)) =
      solidBasisFun d β γ μ idx.1.1 n
        (((UnitBallJacobi.ballOrthogonalEquivLp hμ idx.1.1).symm
          (b idx.1.1 idx.2) : UnitBallJacobi.ballOrthogonalSubmodule d μ idx.1.1) :
          MvPolynomial (Fin d) ℝ) := by
  rw [solidOrthBasis, Module.Basis.mk_apply]

/-- Orthogonality and squared-norm formula `(4.5)` for `solidOrthBasis` in
`paraboloidSolidMeasure d β γ μ`. -/
theorem integral_solidOrthBasis_mul {d : ℕ} (hd : 1 ≤ d) {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ)
    {ι : ℕ → Type*} [∀ m, Fintype (ι m)] [∀ m, DecidableEq (ι m)]
    (b : ∀ m, OrthonormalBasis (ι m) ℝ (UnitBallJacobi.ballOrthogonalLpSubmodule d μ m))
    (n : ℕ) (i j : Σ m : Fin (n + 1), ι m.1) :
    ∫ p, ((solidOrthBasis hd hβμ hγ hμ b n i : solidOrthSubmodule d β γ μ n) : C(_, ℝ)) p *
        ((solidOrthBasis hd hβμ hγ hμ b n j : solidOrthSubmodule d β γ μ n) : C(_, ℝ)) p
        ∂(paraboloidSolidMeasure d β γ μ) =
      if i = j then solidBasisNormSq d β γ μ i.1.1 n else 0 := by
  rw [coe_solidOrthBasis_apply, coe_solidOrthBasis_apply]
  simpa [Sigma.mk.inj_iff] using
    pairwise_integral_solidBasisLe hd hβμ hγ hμ b n ⟨⟨n, Nat.lt_succ_self n⟩, i⟩
      ⟨⟨n, Nat.lt_succ_self n⟩, j⟩

/-- Convenience specialization of `solidOrthBasis` under `0 ≤ μ` and `-((d + 1) / 2) < β`. -/
def solidOrthBasis_of_nonneg_mu {d : ℕ} (hd : 1 ≤ d) {β γ μ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) (hμ0 : 0 ≤ μ)
    {ι : ℕ → Type*} [∀ m, Fintype (ι m)]
    (b : ∀ m, OrthonormalBasis (ι m) ℝ (UnitBallJacobi.ballOrthogonalLpSubmodule d μ m))
    (n : ℕ) : Module.Basis (Σ m : Fin (n + 1), ι m.1) ℝ (solidOrthSubmodule d β γ μ n) :=
  solidOrthBasis hd (by linarith) hγ (by linarith) b n

private lemma sum_choose_ball_eq_choose {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (m + d - 1).choose m = Nat.choose (n + d) n := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show k + 1 + (d' + 1) - 1 = k + d' + 1 by omega,
      show k + 1 + (d' + 1) = (k + d' + 1) + 1 by omega, show k + 1 = k.succ by rfl,
      show k + (d' + 1) = k + d' + 1 by omega, ← Nat.choose_succ_succ (k + d' + 1) k]

/-- Dimension formula `dim V_n(V^{d + 1}, W_{β, γ, μ}) = choose (n + d) n` (`main.tex:1100-1101`)
for `1 ≤ d`, `-(((d : ℝ) + 1) / 2) < β + μ`, `-1 < γ`, and `-1 / 2 < μ`. -/
theorem finrank_solidOrthSubmodule {d : ℕ} (hd : 1 ≤ d) {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ) (n : ℕ) :
    Module.finrank ℝ (solidOrthSubmodule d β γ μ n) = Nat.choose (n + d) n := by
  let b := fun m ↦ stdOrthonormalBasis ℝ (UnitBallJacobi.ballOrthogonalLpSubmodule d μ m)
  rw [Module.finrank_eq_card_basis (solidOrthBasis hd hβμ hγ hμ b n), Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range (f := fun m ↦ Fintype.card
      (Fin (Module.finrank ℝ (UnitBallJacobi.ballOrthogonalLpSubmodule d μ m))))]
  simp_rw [Fintype.card_fin, UnitBallJacobi.finrank_ballOrthogonalLpSubmodule hμ,
    UnitBallJacobi.finrank_ballOrthogonalSubmodule hd hμ]
  exact sum_choose_ball_eq_choose hd n

/-- Convenience specialization of `finrank_solidOrthSubmodule` under `0 ≤ μ` and
`-( (d + 1) / 2 ) < β`. -/
theorem finrank_solidOrthSubmodule_of_nonneg_mu {d : ℕ} (hd : 1 ≤ d) {β γ μ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) (hμ0 : 0 ≤ μ) (n : ℕ) :
    Module.finrank ℝ (solidOrthSubmodule d β γ μ n) = Nat.choose (n + d) n :=
  finrank_solidOrthSubmodule hd (by linarith) hγ (by linarith) n

/-- Concrete dimension witness: `dim V_2(V^4, W_{1, 0, 1/2}) = 10` at `d = 3`, `n = 2`. -/
theorem finrank_solidOrthSubmodule_three_two :
    Module.finrank ℝ (solidOrthSubmodule 3 1 0 (1 / 2) 2) = 10 := by
  rw [finrank_solidOrthSubmodule (by decide) (by norm_num) (by norm_num) (by norm_num) 2]; decide

/-- Boundary integrability witness at `d = 2, β = -5 / 4, μ = -3 / 8, γ = 0`:
`β > -(d + 1) / 2` and `μ > -1 / 2` hold, yet `β + μ + (d - 1) / 2 = -9 / 8 ≤ -1`, so the
`t`-marginal weight integral diverges to `⊤`. -/
theorem solidMarginalWeight_lintegral_eq_top_witness :
    -(((2 : ℕ) : ℝ) + 1) / 2 < (-5 / 4 : ℝ) ∧ (-1 / 2 : ℝ) < (-3 / 8 : ℝ) ∧ (-1 : ℝ) < (0 : ℝ) ∧
      (∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (t ^ ((-5 / 4 : ℝ) + (-3 / 8) + (((2 : ℕ) : ℝ) - 1) / 2) *
          (1 - t) ^ (0 : ℝ))) = ⊤ := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  by_contra hne
  have hlt : (∫⁻ t in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (t ^ ((-5 / 4 : ℝ) + (-3 / 8) + (((2 : ℕ) : ℝ) - 1) / 2) *
        (1 - t) ^ (0 : ℝ))) < ⊤ := lt_top_iff_ne_top.mpr hne
  have hint : IntegrableOn (fun t : ℝ ↦
      t ^ ((-5 / 4 : ℝ) + (-3 / 8) + (((2 : ℕ) : ℝ) - 1) / 2) * (1 - t) ^ (0 : ℝ))
      (Set.Ioo (0 : ℝ) 1) volume := by
    refine ⟨by fun_prop, ?_⟩; rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_) hlt
    have hnn : 0 ≤ t ^ ((-5 / 4 : ℝ) + (-3 / 8) + (((2 : ℕ) : ℝ) - 1) / 2) *
        (1 - t) ^ (0 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
    rw [← ofReal_norm, Real.norm_of_nonneg hnn]
  have hcongr : IntegrableOn (fun t : ℝ ↦ t ^ ((-1 / 8 : ℝ) - 1) * (1 - t) ^ ((1 : ℝ) - 1))
      (Set.Ioo (0 : ℝ) 1) volume := hint.congr_fun (fun t _ ↦ by norm_num) measurableSet_Ioo
  have hpos := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mp hcongr).1
  norm_num at hpos

end Papers.arxiv_2108_00247
