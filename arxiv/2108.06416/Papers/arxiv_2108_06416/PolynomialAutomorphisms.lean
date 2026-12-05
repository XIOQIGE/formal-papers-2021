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

public import PaperLib.RingTheory.Jacobian.PolyMap
public import Papers.arxiv_2108_06416.BernoulliBlowup
public import Papers.arxiv_2108_06416.CubicPolynomialMaps
public import Papers.arxiv_2108_06416.Defs
public import Papers.arxiv_2108_06416.Injectivity

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.RingTheory.Jacobian.InjectiveAutomorphism
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Constant Jacobian Determinant and Theorem 2 (`arXiv:2108.06416v8` §4.1)

Formalization of the constant formal Jacobian determinant `λ ^ n` of `M_t(X) = λ X + H_t(X)`
under nilpotency of `JH_t`, unconditional verification of `(G3*)` for the realified family under
`SatisfiesPolyPropI`, `SatisfiesPolyPropII`, and `SatisfiesPolyPropIV`, parameterwise polynomial
invertibility from injectivity via `hasPolyInverse_iff_euclideanSpace_injective`, and the
shift-family formulation `theorem_two_of_shifts` of Theorem 2 (`\label{FT}`).

## Main declarations

* `Papers.«arxiv-2108.06416».det_jacobianMatrix_shiftedLinearCubicPoly`,
  `Papers.«arxiv-2108.06416».isUnit_det_jacobianMatrix_shiftedLinearCubicPoly`,
  `Papers.«arxiv-2108.06416».det_jacobianMatrix_shiftedLinearCubicPoly_fin2_ne`:
  constant formal Jacobian determinant `C ((lam : ℂ) ^ n)` of `shiftedLinearCubicPoly lam H t`
  and the `n = 2` witness distinguishing `(-2)^2 = 4` from `-2`.
* `Papers.«arxiv-2108.06416».satisfiesG3Star_realify_shiftedLinearCubic`:
  unconditional verification of `(G3*)` from `SatisfiesPolyPropI`, `SatisfiesPolyPropII`, and
  `SatisfiesPolyPropIV`.
* `Papers.«arxiv-2108.06416».isPseudoPartiallyInjective_shiftedLinearCubic_of_shifts`:
  pseudo partial injectivity via the shifted-difference reduction.
* `Papers.«arxiv-2108.06416».theorem_two_hasPolyInverse_at`,
  `Papers.«arxiv-2108.06416».theorem_two_of_shifts`:
  Theorem 2 (`\label{FT}`): parameterwise polynomial invertibility from injectivity, together with
  sub-threshold norm contraction, `(G1)`–`(G3*)` + `IsGNUAS`, `IsPseudoPartiallyInjective`, and
  parameterwise polynomial invertibility at injective parameters `t ≥ 0` from `(i)`–`(iii)`,
  `\eqref{est-cubica}` + `H2)`, `H3)`, and shift-family `IsShiftForwardComplete` /
  `SatisfiesBNNMYC`.

## Source correspondence

* `main.tex` (`arXiv:2108.06416v8`, §4.1, lines 885–1197):
  `\label{M_t}` (`(i)`–`(iii)`, lines 892–906), `\label{N_t}` (lines 920–926), Jacobian
  determinant remark following Remark 11 (`\label{L4}`, line 1065), and Theorem 2 (`\label{FT}`,
  `H1)`–`H3)`, `\label{robustez}`, `\label{familia lineal}`, lines 1114–1197).

## Formalization Notes

* At `main.tex:1065` (following Remark 11, `\label{L4}`), the prose states that the Jacobian of
  `M_t(x) = λ x + H(t, x)` satisfying `(i)`–`(iii)` has constant determinant `λ < 0`; in
  dimension `n` the exact determinant is `λ ^ n`, proved in
  `det_jacobianMatrix_shiftedLinearCubicPoly` and witnessed in `n = 2` by
  `det_jacobianMatrix_shiftedLinearCubicPoly_fin2_ne`.
* Theorem 2 (`\label{FT}`, `main.tex:1114–1195`) invokes three steps that require refinement under
  the printed hypotheses:
  1. *Step 1 (`main.tex:1137–1167`, Bernoulli comparison ODE `\label{auxiliaire}`)*: `λ < 0`
     together with `SatisfiesPolyPropI`–`SatisfiesPolyPropIV` does not guarantee `(G1)` for
     `M_bar` outside the sub-threshold ball (`BernoulliBlowup.lean`:
     `bernoulli_comparison_blowup_counterexample`, `rotating_cubic_blowup_counterexample`,
     `not_satisfiesG1_realify_rotatingCubic`).
  2. *Shift completeness and `B-NUMYC` (`main.tex:1118`, `1191`)*: `BoundedNNMYConjectureFor` is
     refuted in every positive dimension (`Injectivity.lean`,
     `DimensionRunawayCounterexample.lean`), and `(G1)`, `(G2)`, `(G3*)` do not force
     `IsShiftForwardComplete` for shifted-difference systems
     (`NarrowingChannelCounterexample.lean`).
  3. *Theorem 1 quantifier swap (`main.tex:832–866`, `1128–1129`, `1191–1193`)*: applying
     `SatisfiesBNNMYC` to fixed spatial shifts establishes `IsPseudoPartiallyInjective` rather
     than `IsPartiallyInjective` (`Injectivity.lean`, `ShiftInjectivityCounterexample.lean`), so
     existence of an injective time parameter `t ≥ τ` cannot be deduced without an independent
     partial-injectivity mechanism.
* Accordingly, `theorem_two_of_shifts` establishes all unconditionally valid conclusions from
  `lam < 0`, `SatisfiesPolyPropI`–`SatisfiesPolyPropIV`, `IsShiftForwardComplete`, and
  shift-family `SatisfiesBNNMYC` without assuming `IsPartiallyInjective` as an extra hypothesis:
  sub-threshold norm contraction, `(G1)`–`(G3*)` + `IsGNUAS` for `M_bar`,
  `IsPseudoPartiallyInjective (evalPolyFamily (shiftedLinearCubicPoly lam H))`, and parameterwise
  `MvPolynomial.HasPolyInverse` at every injective `t ≥ 0` (via `theorem_two_hasPolyInverse_at`).
-/

public section

namespace Papers.arxiv_2108_06416

open Filter Function MeasureTheory Matrix MvPolynomial Set
open scoped NNReal Topology Polynomial

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "CEuc " n:arg => EuclideanSpace ℂ (Fin n)
local notation "Op " n:arg => EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)

/-! ### 1. Constant Jacobian Determinant (`\label{M_t}`) -/

section ConstantJacobianDeterminant

private lemma det_smul_one_add_of_isNilpotent {n : ℕ} (c : ℂ) {J : Matrix (Fin n) (Fin n) ℂ}
    (hJ : IsNilpotent J) : (c • (1 : Matrix (Fin n) (Fin n) ℂ) + J).det = c ^ n := by
  have hpow_lin : ∀ k : ℕ, (Matrix.toLin' J) ^ k = Matrix.toLin' (J ^ k) := fun k ↦ by
    induction k with
    | zero => ext v; simp
    | succ k ih => rw [pow_succ, pow_succ, ih, Module.End.mul_eq_comp, ← Matrix.toLin'_mul]
  have hlin_nil : IsNilpotent (Matrix.toLin' J) := by
    obtain ⟨k, hk⟩ := hJ; exact ⟨k, by rw [hpow_lin, hk, map_zero]⟩
  have htoMat : LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n))
      (Matrix.toLin' J) = J := by ext i j; simp
  have hchar : J.charpoly = Polynomial.X ^ n := by
    rw [← htoMat, LinearMap.charpoly_toMatrix]
    simpa [Module.finrank_fin_fun] using hlin_nil.charpoly_eq_X_pow_finrank
  have heval_char : J.charpoly.eval (-c) = ((-c) • (1 : Matrix (Fin n) (Fin n) ℂ) - J).det := by
    rw [Matrix.charpoly]
    change (Polynomial.evalRingHom (-c)) J.charmatrix.det = _
    rw [RingHom.map_det]
    congr 1; ext i j; by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
  have hneg_eq : (-c) • (1 : Matrix (Fin n) (Fin n) ℂ) - J =
      -(c • (1 : Matrix (Fin n) (Fin n) ℂ) + J) := by ext i j; simp; ring
  rw [hchar, Polynomial.eval_pow, Polynomial.eval_X, hneg_eq, Matrix.det_neg,
    Fintype.card_fin] at heval_char
  have hpow : (-c) ^ n = (-1 : ℂ) ^ n * c ^ n := by rw [← mul_pow]; ring_nf
  rw [hpow] at heval_char
  exact (mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) heval_char).symm

/-- Under property `(ii)`, the formal Jacobian matrix of `shiftedLinearCubicPoly lam H t` at any
`t ≥ 0` has constant determinant `C ((lam : ℂ) ^ n)`. -/
theorem det_jacobianMatrix_shiftedLinearCubicPoly {n : ℕ} (lam : ℝ)
    {H : ℝ → Fin n → MvPolynomial (Fin n) ℂ} (hII : SatisfiesPolyPropII H) {t : ℝ} (ht : 0 ≤ t) :
    (MvPolynomial.jacobianMatrix (shiftedLinearCubicPoly lam H t)).det =
      MvPolynomial.C ((lam : ℂ) ^ n) := by
  have hII' := satisfiesPolyPropII_iff.mp hII
  refine MvPolynomial.funext fun z ↦ ?_
  rw [eval_C, RingHom.map_det (MvPolynomial.eval z)]
  have hmap : (MvPolynomial.eval z).mapMatrix
      (MvPolynomial.jacobianMatrix (shiftedLinearCubicPoly lam H t)) =
      (lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + TauCeti.jacobiMatrixAt (H t) z := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, MvPolynomial.jacobianMatrix_apply,
      shiftedLinearCubicPoly_apply]
    by_cases hij : i = j
    · subst hij; simp [TauCeti.jacobiMatrixAt_apply]
    · simp [TauCeti.jacobiMatrixAt_apply, pderiv_X, hij]
  rw [hmap]
  exact det_smul_one_add_of_isNilpotent (lam : ℂ) ((hII' t ht).1 z)

/-- When `lam < 0` and property `(ii)` holds, the formal Jacobian determinant of
`shiftedLinearCubicPoly lam H t` (`t ≥ 0`) is a unit in `MvPolynomial (Fin n) ℂ`. -/
theorem isUnit_det_jacobianMatrix_shiftedLinearCubicPoly {n : ℕ} {lam : ℝ} (hlam : lam < 0)
    {H : ℝ → Fin n → MvPolynomial (Fin n) ℂ} (hII : SatisfiesPolyPropII H) {t : ℝ} (ht : 0 ≤ t) :
    IsUnit (MvPolynomial.jacobianMatrix (shiftedLinearCubicPoly lam H t)).det := by
  rw [det_jacobianMatrix_shiftedLinearCubicPoly lam hII ht]
  have hne : ((lam : ℂ) ^ n) ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr hlam.ne)
  exact MvPolynomial.C.isUnit_map (Ne.isUnit hne)

/-- Concrete discrepancy witness for the prose remark following Remark 11 (`\label{L4}`,
`arXiv:2108.06416v8` `main.tex:1065`): in dimension `n = 2` with `lam = -2 < 0` and `H = 0`
(satisfying `(i)`–`(iii)` via `SatisfiesPolyPropI` and `SatisfiesPolyPropII`), the constant
Jacobian determinant is `(-2)² = 4`, not `-2`. -/
theorem det_jacobianMatrix_shiftedLinearCubicPoly_fin2_ne :
    let H : ℝ → Fin 2 → MvPolynomial (Fin 2) ℂ := fun _ _ ↦ 0
    SatisfiesPolyPropI (-2) H ∧ SatisfiesPolyPropII H ∧
      (MvPolynomial.jacobianMatrix (shiftedLinearCubicPoly (-2) H 0)).det =
        MvPolynomial.C (4 : ℂ) ∧
      (MvPolynomial.jacobianMatrix (shiftedLinearCubicPoly (-2) H 0)).det ≠
        MvPolynomial.C (-2 : ℂ) := by
  let H : ℝ → Fin 2 → MvPolynomial (Fin 2) ℂ := fun _ _ ↦ 0
  have hI : SatisfiesPolyPropI (-2) H := satisfiesPolyPropI_iff.mpr fun z ↦ by
    have hfun : (fun t ↦ evalPolyFamily (shiftedLinearCubicPoly (-2) H) t z) =
        fun _ ↦ ((-2 : ℝ) : ℂ) • z := by
      ext t i; simp [H]
    rw [hfun]
    exact continuousOn_const
  have hII : SatisfiesPolyPropII H := satisfiesPolyPropII_iff.mpr fun _ _ ↦ ⟨fun z ↦ ⟨1, by
    ext i j; simp [H, TauCeti.jacobiMatrixAt_apply]⟩, fun _ ↦ Or.inl rfl⟩
  have hdet : (MvPolynomial.jacobianMatrix (shiftedLinearCubicPoly (-2) H 0)).det =
      MvPolynomial.C (4 : ℂ) := by
    rw [det_jacobianMatrix_shiftedLinearCubicPoly (-2) hII le_rfl]
    norm_num
  refine ⟨hI, hII, hdet, fun hne ↦ ?_⟩
  rw [hdet] at hne
  have hc := MvPolynomial.C_injective (Fin 2) ℂ hne
  norm_num at hc

end ConstantJacobianDeterminant

/-! ### 2. Unconditional `(G3*)` and Theorem 2 (`\label{FT}`) -/

section TheoremTwo

private lemma norm_linEvol_smul_id_add_le {m : ℕ} {lam δ : ℝ} {B : ℝ → Op m}
    (hB : LocallyIntegrableOn B (Ici 0) volume) (hδ : 0 ≤ δ) {T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    (hbnd : ∀ t : ℝ, T₀ ≤ t → ‖B t‖ ≤ δ) {s t : ℝ} (hs : T₀ ≤ s) (hst : s ≤ t) :
    ‖linEvol (fun τ ↦ lam • ContinuousLinearMap.id ℝ (Euc m) + B τ) t s‖ ≤
      Real.exp ((lam + δ) * (t - s)) := by
  let A₀ : ℝ → Op m := fun _ ↦ lam • ContinuousLinearMap.id ℝ (Euc m)
  let A : ℝ → Op m := fun τ ↦ A₀ τ + B τ
  have hA₀ : LocallyIntegrableOn A₀ (Ici 0) volume := locallyIntegrableOn_const _
  have hA : LocallyIntegrableOn A (Ici 0) volume := hA₀.add hB
  have hs0 : 0 ≤ s := hT₀.trans hs
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun v ↦ ?_
  let u : ℝ → ℝ := fun r ↦ Real.exp (-lam * (r - s)) * ‖linEvol A r s v‖
  have hlin_cont : ContinuousOn (fun r ↦ linEvol A r s v) (Icc s t) :=
    (ContinuousLinearMap.apply ℝ (Euc m) v).continuous.comp_continuousOn
      ((continuousOn_linEvol hA).comp (continuousOn_id.prodMk continuousOn_const)
        fun r hr ↦ ⟨hs0.trans hr.1, hs0⟩)
  have hu_cont : ContinuousOn u (Icc s t) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul hlin_cont.norm
  have hle_int : ∀ r ∈ Icc s t, u r ≤ ‖v‖ + ∫ τ in s..r, δ * u τ := fun r hr ↦ by
    have hr0 : 0 ≤ r := hs0.trans hr.1
    have hduh := linEvol_add_eq_duhamel hA₀ hB hr0 hs0 v
    change linEvol A r s v = linEvol A₀ r s v + ∫ τ in s..r, linEvol A₀ r τ (B τ (linEvol A τ s v))
      at hduh
    rw [linEvol_const_smul_id lam hr0 hs0, smul_apply,
      ContinuousLinearMap.id_apply] at hduh
    have hint_rhs : IntervalIntegrable
        (fun τ ↦ Real.exp (lam * (r - τ)) * (δ * ‖linEvol A τ s v‖)) volume s r :=
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
        (continuousOn_const.mul (hlin_cont.mono (Icc_subset_Icc_right hr.2)).norm))
        |>.intervalIntegrable_of_Icc hr.1
    have hnorm_int : ‖∫ τ in s..r, linEvol A₀ r τ (B τ (linEvol A τ s v))‖ ≤
        ∫ τ in s..r, Real.exp (lam * (r - τ)) * (δ * ‖linEvol A τ s v‖) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hr.1 (Eventually.of_forall fun τ hτ ↦ ?_)
        hint_rhs
      have hτT : T₀ ≤ τ := hs.trans hτ.1.le
      have hτ0 : 0 ≤ τ := hT₀.trans hτT
      rw [linEvol_const_smul_id lam hr0 hτ0, smul_apply,
        ContinuousLinearMap.id_apply, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (((B τ).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hbnd τ hτT) (norm_nonneg _)))
        (Real.exp_nonneg _)
    have hnorm_A : ‖linEvol A r s v‖ ≤ Real.exp (lam * (r - s)) * ‖v‖ +
        ∫ τ in s..r, Real.exp (lam * (r - τ)) * (δ * ‖linEvol A τ s v‖) := by
      rw [hduh]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hnorm_A (Real.exp_nonneg (-lam * (r - s)))
    have hinv_exp : Real.exp (-lam * (r - s)) * Real.exp (lam * (r - s)) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    rw [mul_add, ← mul_assoc, hinv_exp, one_mul, ← intervalIntegral.integral_const_mul] at hmul
    refine hmul.trans_eq ?_
    congr 1
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    dsimp only [u]
    have hexp : Real.exp (-lam * (r - s)) * Real.exp (lam * (r - τ)) =
        Real.exp (-lam * (τ - s)) := by rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-lam * (r - s)) * (Real.exp (lam * (r - τ)) * (δ * ‖linEvol A τ s v‖))
        = (Real.exp (-lam * (r - s)) * Real.exp (lam * (r - τ))) * (δ * ‖linEvol A τ s v‖) := by
          ring
      _ = δ * (Real.exp (-lam * (τ - s)) * ‖linEvol A τ s v‖) := by rw [hexp]; ring
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (Eventually.of_forall fun _ ↦ hδ)
    hle_int t ⟨hst, le_rfl⟩
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - s) δ] at hgron
  have hmul := mul_le_mul_of_nonneg_left hgron (Real.exp_nonneg (lam * (t - s)))
  have hleft : Real.exp (lam * (t - s)) * u t = ‖linEvol A t s v‖ := by
    dsimp only [u]
    rw [← mul_assoc, ← Real.exp_add, show lam * (t - s) + -lam * (t - s) = 0 by ring,
      Real.exp_zero, one_mul]
  rw [hleft] at hmul
  refine hmul.trans_eq ?_
  calc Real.exp (lam * (t - s)) * (‖v‖ * Real.exp (δ * (t - s)))
      = (Real.exp (lam * (t - s)) * Real.exp (δ * (t - s))) * ‖v‖ := by ring
    _ = Real.exp ((lam + δ) * (t - s)) * ‖v‖ := by rw [← Real.exp_add]; congr 2; ring

/-- Unconditional verification of `(G3*)` for the realified shifted cubic polynomial family
(Step 2 of `\label{FT}`): whenever `lam < 0` and `H` satisfies `(i)`–`(iii)` and `H3)`
(`SatisfiesPolyPropI`, `SatisfiesPolyPropII`, and `SatisfiesPolyPropIV`), the realification
`realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H))` satisfies `SatisfiesG3Star`. -/
theorem satisfiesG3Star_realify_shiftedLinearCubic {n : ℕ} {lam : ℝ} (hlam : lam < 0)
    {H : ℝ → Fin n → MvPolynomial (Fin n) ℂ} (hI : SatisfiesPolyPropI lam H)
    (hII : SatisfiesPolyPropII H) (hIV : SatisfiesPolyPropIV lam H) :
    SatisfiesG3Star (realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H))) := by
  let M_bar := realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H))
  rw [satisfiesG3Star_iff]
  intro ω hω μ hμ_spec
  by_contra hμ_not_lt
  have hμ_nonneg : 0 ≤ μ := not_lt.mp hμ_not_lt
  let ω_C : ℝ → CEuc n := fun t ↦ (complexToRealEuclidean n).symm (ω t)
  have hωC : IsBoundedPiecewiseContinuous ω_C := by
    obtain ⟨hpc, B_ω, hB_ω⟩ := isBoundedPiecewiseContinuous_iff.mp hω
    refine isBoundedPiecewiseContinuous_iff.mpr ⟨isPiecewiseContinuousOnIci_iff.mpr fun T hT ↦ ?_,
      B_ω, fun t ht ↦ ?_⟩
    · obtain ⟨hbdd, S, hcont⟩ := isPiecewiseContinuousOnIci_iff.mp hpc T hT
      refine ⟨?_, S, (complexToRealEuclidean n).symm.continuous.comp_continuousOn hcont⟩
      have himg : ((fun t ↦ ‖ω_C t‖) '' Icc 0 T) = ((fun t ↦ ‖ω t‖) '' Icc 0 T) := by
        ext r; simp [ω_C]
      rw [himg]; exact hbdd
    · dsimp only [ω_C]; rw [LinearIsometryEquiv.norm_map]; exact hB_ω t ht
  obtain ⟨ε, hε, hIV_ω⟩ := satisfiesPolyPropIV_iff.mp hIV
  obtain ⟨T_ω, δ, hδ_lt, hJB⟩ := hIV_ω ω_C hωC
  let δ_p : ℝ := max δ 0
  let T₀ : ℝ := max 0 T_ω
  have hT₀ : 0 ≤ T₀ := le_max_left 0 T_ω
  have hδp_nonneg : 0 ≤ δ_p := le_max_right δ 0
  have hδp_lt : δ_p < -lam := max_lt hδ_lt (neg_pos.mpr hlam)
  let α : ℝ := -(lam + δ_p)
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  let A : ℝ → Op (2 * n) := fun t ↦ fderiv ℝ (M_bar t) (ω t)
  let B : ℝ → Op (2 * n) := fun t ↦ realifyCLM (fderiv ℂ (evalPolyFamily H t) (ω_C t))
  have hA_eq : A = fun t ↦ lam • ContinuousLinearMap.id ℝ (Euc (2 * n)) + B t :=
    funext fun t ↦ fderiv_realify_shiftedLinearCubicPoly lam H t (ω t)
  have hA_loc : LocallyIntegrableOn A (Ici 0) volume :=
    locallyIntegrableOn_comp_piecewiseContinuous
      (continuousOn_fderiv_realify_shiftedLinearCubicPoly hI hII) hω.isPiecewiseContinuousOnIci
  have hB_loc : LocallyIntegrableOn B (Ici 0) volume := by
    have hsub : B = fun t ↦ A t - lam • ContinuousLinearMap.id ℝ (Euc (2 * n)) := by
      ext1 t; rw [hA_eq]; simp
    rw [hsub]; exact hA_loc.sub (locallyIntegrableOn_const _)
  have hB_bnd : ∀ t : ℝ, T₀ ≤ t → ‖B t‖ ≤ δ_p := fun t ht ↦ by
    have ht0 : 0 ≤ t := hT₀.trans ht
    have htT : T_ω ≤ t := (le_max_right 0 T_ω).trans ht
    dsimp only [B]
    rw [norm_realifyCLM]
    calc ‖fderiv ℂ (evalPolyFamily H t) (ω_C t)‖
        ≤ δ * Real.exp (-ε * t) := hJB t ht0 htT
      _ ≤ δ_p * Real.exp (-ε * t) :=
          mul_le_mul_of_nonneg_right (le_max_left δ 0) (Real.exp_nonneg _)
      _ ≤ δ_p * 1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by nlinarith)) hδp_nonneg
      _ = δ_p := mul_one δ_p
  have htail : ∀ s t : ℝ, T₀ ≤ s → s ≤ t → ‖linEvol A t s‖ ≤ Real.exp (-α * (t - s)) := by
    intro s t hs hst
    rw [hA_eq]
    simpa only [α, neg_neg] using norm_linEvol_smul_id_add_le hB_loc hδp_nonneg hT₀ hB_bnd hs hst
  have hK_comp : IsCompact (Icc 0 T₀ ×ˢ Icc 0 T₀) := isCompact_Icc.prod isCompact_Icc
  have hscaled_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ ‖linEvol A p.1 p.2‖ * Real.exp (α * (p.1 - p.2)))
      (Icc 0 T₀ ×ˢ Icc 0 T₀) :=
    (((continuousOn_linEvol hA_loc).mono (prod_mono Icc_subset_Ici_self Icc_subset_Ici_self)).norm)
      |>.mul ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_fst.sub continuous_snd))).continuousOn)
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn hscaled_cont
  let K : ℝ := max M₀ 1
  have hK_ge : 1 ≤ K := le_max_right M₀ 1
  have hall : ∀ t s : ℝ, 0 ≤ s → s ≤ t → ‖linEvol A t s‖ ≤ K * Real.exp (-α * (t - s)) := by
    intro t s hs hst
    have ht : 0 ≤ t := hs.trans hst
    by_cases htT : t ≤ T₀
    · have hp : (t, s) ∈ Icc 0 T₀ ×ˢ Icc 0 T₀ := ⟨⟨ht, htT⟩, ⟨hs, hst.trans htT⟩⟩
      have hb := hM₀ (t, s) hp
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))] at hb
      have hbK : ‖linEvol A t s‖ * Real.exp (α * (t - s)) ≤ K :=
        hb.trans (le_max_left M₀ 1)
      have hmul := mul_le_mul_of_nonneg_right hbK (Real.exp_nonneg (-α * (t - s)))
      rwa [mul_assoc, ← Real.exp_add, show α * (t - s) + -α * (t - s) = 0 by ring,
        Real.exp_zero, mul_one] at hmul
    · by_cases hsT : T₀ ≤ s
      · exact (htail s t hsT hst).trans
          (by simpa using mul_le_mul_of_nonneg_right hK_ge (Real.exp_nonneg _))
      · have hs_lt : s < T₀ := not_le.mp hsT
        have ht_gt : T₀ < t := not_le.mp htT
        have hp : (T₀, s) ∈ Icc 0 T₀ ×ˢ Icc 0 T₀ := ⟨⟨hT₀, le_rfl⟩, ⟨hs, hs_lt.le⟩⟩
        have hb := hM₀ (T₀, s) hp
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))] at hb
        have hbK : ‖linEvol A T₀ s‖ * Real.exp (α * (T₀ - s)) ≤ K :=
          hb.trans (le_max_left M₀ 1)
        have h1 : ‖linEvol A T₀ s‖ ≤ K * Real.exp (-α * (T₀ - s)) := by
          have hm := mul_le_mul_of_nonneg_right hbK (Real.exp_nonneg (-α * (T₀ - s)))
          rwa [mul_assoc, ← Real.exp_add, show α * (T₀ - s) + -α * (T₀ - s) = 0 by ring,
            Real.exp_zero, mul_one] at hm
        have h2 : ‖linEvol A t T₀‖ ≤ Real.exp (-α * (t - T₀)) := htail T₀ t le_rfl ht_gt.le
        rw [← linEvol_comp hA_loc ht hT₀ hs]
        calc ‖(linEvol A t T₀).comp (linEvol A T₀ s)‖
            ≤ ‖linEvol A t T₀‖ * ‖linEvol A T₀ s‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ Real.exp (-α * (t - T₀)) * (K * Real.exp (-α * (T₀ - s))) :=
              mul_le_mul h2 h1 (norm_nonneg _) (Real.exp_nonneg _)
          _ = K * (Real.exp (-α * (t - T₀)) * Real.exp (-α * (T₀ - s))) := by ring
          _ = K * Real.exp (-α * (t - s)) := by rw [← Real.exp_add]; congr 2; ring
  have hnues : IsNUESOnWith (fun t ↦ A t - μ • ContinuousLinearMap.id ℝ (Euc (2 * n)))
      (Ici 0) K (α + μ) 0 := by
    refine isNUESOnWith_iff.mpr ⟨Subset.rfl, hK_ge, by linarith, le_rfl, by linarith,
      fun t ht s hs hst ↦ ?_⟩
    rw [linEvol_sub_smul_id hA_loc μ ht hs, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc Real.exp (-μ * (t - s)) * ‖linEvol A t s‖
        ≤ Real.exp (-μ * (t - s)) * (K * Real.exp (-α * (t - s))) :=
          mul_le_mul_of_nonneg_left (hall t s hs hst) (Real.exp_nonneg _)
      _ = K * (Real.exp (-μ * (t - s)) * Real.exp (-α * (t - s))) := by ring
      _ = K * Real.exp (-(α + μ) * (t - s) + 0 * s) := by rw [← Real.exp_add]; congr 2; ring
  exact (mem_nonuniformSpectrum_iff.mp hμ_spec)
    (admitsNUED_iff.mpr ⟨_, K, α + μ, 0,
      (isNUESOnWith_iff_hasNUEDOnWith_id _ _ _ _ _).mp hnues⟩)

private lemma satisfiesG1_realify_shiftedLinearCubic_of_shiftComplete {n : ℕ} (lam : ℝ)
    {H : ℝ → Fin n → MvPolynomial (Fin n) ℂ} (hI : SatisfiesPolyPropI lam H)
    (hII : SatisfiesPolyPropII H)
    (hfc : IsShiftForwardComplete (realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H)))) :
    SatisfiesG1 (realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H))) := by
  let M_bar := realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H))
  refine satisfiesG1_iff.mpr ⟨continuousOn_uncurry_realify_shiftedLinearCubicPoly hI hII,
    fun t _ ↦ (contDiff_realify_evalPolyFamily _ t).of_le le_top,
    continuousOn_fderiv_realify_shiftedLinearCubicPoly hI hII, fun t₀ ht₀ x₀ ↦ ?_⟩
  obtain ⟨z, hz⟩ := isShiftForwardComplete_iff.mp hfc 0 t₀ ht₀ x₀
  refine ⟨z, isForwardSol_iff.mpr ⟨hz.initial, fun t ht ↦ ?_⟩⟩
  refine (hz.hasDerivWithinAt ht).congr_deriv ?_
  have hM0 := satisfiesG2_iff.mp (satisfiesG2_realify_shiftedLinearCubic lam hII)
  rw [shiftDiffField_apply, add_zero, hM0 t (ht₀.trans ht), sub_zero]

/-- Pseudo partial injectivity of `evalPolyFamily (shiftedLinearCubicPoly lam H)` assuming every
spatial shift of the realified vector field has global forward solutions and satisfies
`SatisfiesBNNMYC`. -/
theorem isPseudoPartiallyInjective_shiftedLinearCubic_of_shifts {n : ℕ} {lam : ℝ} (hlam : lam < 0)
    {H : ℝ → Fin n → MvPolynomial (Fin n) ℂ} (hI : SatisfiesPolyPropI lam H)
    (hII : SatisfiesPolyPropII H) (hIV : SatisfiesPolyPropIV lam H)
    (hfc : IsShiftForwardComplete (realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H))))
    (hb : ∀ x : Euc (2 * n),
      SatisfiesBNNMYC
        (shiftDiffField (realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H))) x)) :
    IsPseudoPartiallyInjective (evalPolyFamily (shiftedLinearCubicPoly lam H)) :=
  isPseudoPartiallyInjective_realifyFamily_iff.mp <|
    isPseudoPartiallyInjective_of_satisfiesBNNMYC_shifts
      (satisfiesG1_realify_shiftedLinearCubic_of_shiftComplete lam hI hII hfc)
      (satisfiesG3Star_realify_shiftedLinearCubic hlam hI hII hIV) hfc hb

/-- At any parameter `t` where `evalPolyFamily (shiftedLinearCubicPoly lam H) t` is injective on
`ℂⁿ`, the polynomial map `shiftedLinearCubicPoly lam H t` admits a two-sided polynomial inverse. -/
theorem theorem_two_hasPolyInverse_at {n : ℕ} (lam : ℝ)
    (H : ℝ → Fin n → MvPolynomial (Fin n) ℂ) {t : ℝ}
    (hinj : Function.Injective (evalPolyFamily (shiftedLinearCubicPoly lam H) t)) :
    MvPolynomial.HasPolyInverse (shiftedLinearCubicPoly lam H t) := by
  refine (MvPolynomial.hasPolyInverse_iff_euclideanSpace_injective
    (shiftedLinearCubicPoly lam H t)).mpr fun z₁ z₂ h ↦ hinj ?_
  ext i
  rw [evalPolyFamily_apply, evalPolyFamily_apply]
  exact congrArg (fun w : CEuc n ↦ w i) h

/-- Honest shift-family form of Theorem 2 (`\label{FT}`, `main.tex:1114-1195`): assuming
`lam < 0`, `SatisfiesPolyPropI`–`SatisfiesPolyPropIV` (encoding `\label{M_t}` `(i)`–`(iii)`,
`\eqref{est-cubica}` + `H2)`, and `H3)` `\label{robustez}`), `IsShiftForwardComplete`, and
`SatisfiesBNNMYC` on all spatial shifts of the realified vector field `M_bar := realifyFamily
(evalPolyFamily (shiftedLinearCubicPoly lam H))` (without assuming `IsPartiallyInjective`),
the theorem establishes:
1. sub-threshold norm contraction on an invariant ball `‖x₀‖ < B`;
2. `(G1)`, `(G2)`, `(G3*)`, and `IsGNUAS` for `M_bar`;
3. `IsPseudoPartiallyInjective (evalPolyFamily (shiftedLinearCubicPoly lam H))`;
4. parameterwise polynomial invertibility `MvPolynomial.HasPolyInverse` at every parameter `t ≥ 0`
   where `evalPolyFamily (shiftedLinearCubicPoly lam H) t` is injective. -/
theorem theorem_two_of_shifts {n : ℕ} {lam C : ℝ} {a : ℝ → ℝ}
    (hlam : lam < 0) {H : ℝ → Fin n → MvPolynomial (Fin n) ℂ} (hI : SatisfiesPolyPropI lam H)
    (hII : SatisfiesPolyPropII H) (hIII : SatisfiesPolyPropIII H C a)
    (hIV : SatisfiesPolyPropIV lam H)
    (hfc : IsShiftForwardComplete (realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H))))
    (hb : ∀ x : Euc (2 * n),
      SatisfiesBNNMYC
        (shiftDiffField (realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H))) x)) :
    let M_bar := realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H))
    (∃ B > 0, ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc (2 * n), ‖x₀‖ < B →
      ∀ x, IsForwardSol M_bar t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ ≤ ‖x₀‖) ∧
    (SatisfiesG1 M_bar ∧ SatisfiesG2 M_bar ∧ SatisfiesG3Star M_bar ∧ IsGNUAS M_bar) ∧
    IsPseudoPartiallyInjective (evalPolyFamily (shiftedLinearCubicPoly lam H)) ∧
    (∀ t : ℝ, 0 ≤ t →
      Function.Injective (evalPolyFamily (shiftedLinearCubicPoly lam H) t) →
        MvPolynomial.HasPolyInverse (shiftedLinearCubicPoly lam H t)) := by
  let M_bar := realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H))
  have hG1 : SatisfiesG1 M_bar :=
    satisfiesG1_realify_shiftedLinearCubic_of_shiftComplete lam hI hII hfc
  have hG2 : SatisfiesG2 M_bar := satisfiesG2_realify_shiftedLinearCubic lam hII
  have hG3S : SatisfiesG3Star M_bar := satisfiesG3Star_realify_shiftedLinearCubic hlam hI hII hIV
  have hGNUAS : IsGNUAS M_bar := by
    have h0_G1 := satisfiesG1_shiftDiffField_of_forwardExists hG1
      (isShiftForwardComplete_iff.mp hfc 0)
    have h0_G2 := satisfiesG2_shiftDiffField M_bar 0
    have h0_G3 := satisfiesG3Star_shiftDiffField hG3S 0
    have h0_gnuas := satisfiesBNNMYC_iff.mp (hb 0) h0_G1 h0_G2 h0_G3
    have hM0 := satisfiesG2_iff.mp hG2
    have hcongr_sol : ∀ (t₀ : ℝ), 0 ≤ t₀ → ∀ (x₀ : Euc (2 * n)) (x : ℝ → Euc (2 * n)),
        IsForwardSol M_bar t₀ x₀ x → IsForwardSol (shiftDiffField M_bar 0) t₀ x₀ x :=
      fun t₀ ht₀ x₀ x hx ↦ isForwardSol_iff.mpr ⟨hx.initial, fun t ht ↦
        (hx.hasDerivWithinAt ht).congr_deriv (by
          rw [shiftDiffField_apply, add_zero, hM0 t (ht₀.trans ht), sub_zero])⟩
    exact isGNUAS_iff.mpr
      ⟨fun t₀ ht₀ η hη ↦ let ⟨δ, hδ, hb⟩ := (isGNUAS_iff.mp h0_gnuas).1 t₀ ht₀ η hη
        ⟨δ, hδ, fun x₀ hx₀ x hx t ht ↦ hb x₀ hx₀ x (hcongr_sol t₀ ht₀ x₀ x hx) t ht⟩,
      fun t₀ ht₀ x₀ x hx ↦ (isGNUAS_iff.mp h0_gnuas).2 t₀ ht₀ x₀ x (hcongr_sol t₀ ht₀ x₀ x hx)⟩
  have huniq := hG1.hasUniqueGlobalForwardSolutions
  obtain ⟨hC, _, ⟨A_max, hA_max⟩, _⟩ := satisfiesPolyPropIII_iff.mp hIII
  let A_pos : ℝ := max A_max 1
  have hAp_pos : 0 < A_pos := lt_of_lt_of_le zero_lt_one (le_max_right A_max 1)
  have ha_le : ∀ t : ℝ, 0 ≤ t → a t ≤ A_pos :=
    fun t ht ↦ (hA_max t ht).trans (le_max_left A_max 1)
  let B : ℝ := Real.sqrt (-lam / (C * A_pos))
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (div_pos (neg_pos.mpr hlam) (mul_pos hC hAp_pos))
  have hsub_contr : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc (2 * n), ‖x₀‖ < B →
      ∀ x, IsForwardSol M_bar t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ ≤ ‖x₀‖ := by
    intro t₀ ht₀ x₀ hx₀ x hx t ht
    obtain ⟨y, hy, hy_bnd⟩ :=
      exists_forwardSol_shiftedLinearCubic_subthreshold hlam hI hII hIII hAp_pos ha_le ht₀ hx₀
    have heq : x t = y t :=
      (eqOn_forwardSol_of_isForwardSol huniq ht₀ hx ht).trans
        (eqOn_forwardSol_of_isForwardSol huniq ht₀ hy ht).symm
    rw [heq]; exact hy_bnd t ht
  have hppi := isPseudoPartiallyInjective_shiftedLinearCubic_of_shifts hlam hI hII hIV hfc hb
  exact ⟨⟨B, hB_pos, hsub_contr⟩, ⟨hG1, hG2, hG3S, hGNUAS⟩, hppi,
    fun _ _ hinj ↦ theorem_two_hasPolyInverse_at lam H hinj⟩

end TheoremTwo

end Papers.arxiv_2108_06416
