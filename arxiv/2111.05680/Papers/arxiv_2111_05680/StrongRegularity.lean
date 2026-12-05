module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Liwei Zhang, "Stability for
   Constrained Minimax Optimization", arXiv:2111.05680v1, https://arxiv.org/abs/2111.05680.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
public import Papers.arxiv_2111_05680.ClarkeKojima
public import Papers.arxiv_2111_05680.JacobianStability
public import Papers.arxiv_2111_05680.KojimaGenEq
public import Papers.arxiv_2111_05680.StrongRegularityEquiv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Clarke Inverse Application, Strong Regularity Equivalence (`th:sR`), and Non-Vacuity Witnesses

Completes Theorem `\label{th:sR}` from Section 4 of Dai and Zhang (2021, `arXiv:2111.05680v1`):
proves pointwise local Lipschitz continuity of `P.kojimaMap`, derives `(b) \implies (c)` via
Clarke's inverse function theorem
(`VariationalAnalysis.LocallyLipschitzAt.clarke_inverse_function`), assembles the full chain
`(a) \implies (b) \implies (c) \iff (d)` (`strong_regularity_characterization`) together with the
`HasUpperJUC` corollary, and provides positive `(2, 2, 1, 1, 1, 1)` witnesses for both `th1` and
`th:sR` (including Property A without upper strict complementarity).

## Main declarations

- `locallyLipschitzAt_kojimaMap`: pointwise local Lipschitz continuity of `P.kojimaMap` under
  `$C^2$` data.
- `isLocalLipschitzHomeoAt_of_locallyLipschitzAt_of_hasMaximalRank`,
  `isLocalLipschitzHomeoAt_kojimaMap_of_hasMaximalRankClarkeJacobian`: `(b) \implies (c)` of
  `\label{th:sR}` via Clarke's inverse function theorem.
- `strong_regularity_characterization`: full chain `(a) \implies (b) \implies (c) \iff (d)` of
  Theorem `\label{th:sR}`.
- `isLocalLipschitzHomeoAt_kojimaMap_of_hasPropertyA`, `isStronglyRegular_of_hasPropertyA`,
  `strongRegularity_of_hasUpperJUC`: direct corollaries under Property A and `HasUpperJUC`.
- `witness_stability_hasUpperJUC_c2Perturbation`, `witness_propertyA_without_upperStrictCompl`:
  positive `(2, 2, 1, 1, 1, 1)` non-vacuity witnesses separating Property A from upper strict
  complementarity.
-/

public section

open Filter Set Matrix
open scoped BigOperators ContDiff Topology NNReal

namespace Papers.arxiv_2111_05680

/-! ### 1. Local Lipschitz Continuity and `(b) ⟹ (c)` via Clarke's Inverse Theorem -/

section ClarkeInverseApplication

/-- Under `$C^2$` problem data at `(xStar, yStar)`, `P.kojimaMap` is pointwise locally Lipschitz
at every primal-dual vector `((xStar, uStar, wStar), (yStar, μStar, ξStar))`. -/
theorem locallyLipschitzAt_kojimaMap {X Y ιH ιG ιh ιg : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {xStar : X} {uStar : ιH → ℝ} {wStar : ιG → ℝ}
    {yStar : Y} {μStar : ιh → ℝ} {ξStar : ιg → ℝ}
    (hobj : ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) (xStar, yStar))
    (hlowerEq : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (xStar, yStar))
    (hlowerIneq : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (xStar, yStar))
    (hupperEq : ∀ j : ιH, ContDiffAt ℝ 2 (P.upperEq j) xStar)
    (hupperIneq : ∀ i : ιG, ContDiffAt ℝ 2 (P.upperIneq i) xStar) :
    VariationalAnalysis.LocallyLipschitzAt P.kojimaMap
      ((xStar, uStar, wStar), (yStar, μStar, ξStar)) := by
  let z₀ : PrimalDual X Y ιH ιG ιh ιg := ((xStar, uStar, wStar), (yStar, μStar, ξStar))
  have hgen_cd : ContDiffAt ℝ 1 P.genEqMap (projPos z₀) := by
    simpa only [projPos_def, z₀] using contDiffAt_genEqMap P (u := uStar) (v := posPart wStar)
      (μ := μStar) (lam := posPart ξStar) hobj hlowerEq hlowerIneq hupperEq hupperIneq
  have hproj_lip : LipschitzWith 1 (projPos (X := X) (Y := Y) (ιH := ιH) (ιG := ιG)
      (ιh := ιh) (ιg := ιg)) :=
    lipschitzWith_primalDual_ineq
      (lipschitzWith_pi_one fun _ _ _ ↦ by simpa using abs_max_sub_max_le_max (0 : ℝ) _ 0 _)
      (lipschitzWith_pi_one fun _ _ _ ↦ by simpa using abs_max_sub_max_le_max (0 : ℝ) _ 0 _)
  have hgen_proj : VariationalAnalysis.LocallyLipschitzAt (fun z ↦ P.genEqMap (projPos z)) z₀ :=
    hgen_cd.locallyLipschitzAt.comp (hproj_lip.locallyLipschitzAt z₀)
  have hterm1 : VariationalAnalysis.LocallyLipschitzAt
      (fun z ↦ flipUpperIneq (P.genEqMap (projPos z))) z₀ :=
    VariationalAnalysis.LocallyLipschitzAt.comp
      (H := flipUpperIneq) (F' := fun z ↦ P.genEqMap (projPos z))
      (flipUpperIneq.lipschitzWith.locallyLipschitzAt (P.genEqMap (projPos z₀))) hgen_proj
  have hneg_lip : LipschitzWith 1 (fun z : PrimalDual X Y ιH ιG ιh ιg ↦
      ineqPad (X := X) (Y := Y) (ιH := ιH) (ιh := ιh) (-negPart z.1.2.2) (negPart z.2.2.2)) :=
    lipschitzWith_iff_dist_le_mul.2 fun z₁ z₂ ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ineqPad_sub]
      have ha : ‖-negPart z₁.1.2.2 - -negPart z₂.1.2.2‖ ≤ ‖z₁ - z₂‖ := by
        rw [neg_sub_neg, norm_sub_rev]
        have h1 := lipschitzWith_negPart.dist_le_mul z₁.1.2.2 z₂.1.2.2
        rw [NNReal.coe_one, one_mul, dist_eq_norm] at h1
        exact h1.trans (norm_ineq1_le (z₁ - z₂))
      have hb : ‖negPart z₁.2.2.2 - negPart z₂.2.2.2‖ ≤ ‖z₁ - z₂‖ := by
        have h2 := lipschitzWith_negPart.dist_le_mul z₁.2.2.2 z₂.2.2.2
        rw [NNReal.coe_one, one_mul, dist_eq_norm] at h2
        exact h2.trans (norm_ineq2_le (z₁ - z₂))
      exact norm_ineqPad_le ha hb
  have h_eq : P.kojimaMap = (fun z ↦ flipUpperIneq (P.genEqMap (projPos z))) +
      (fun z ↦ ineqPad (X := X) (Y := Y) (ιH := ιH) (ιh := ιh)
        (-negPart z.1.2.2) (negPart z.2.2.2)) :=
    funext (kojimaMap_eq_flipUpperIneq_genEqMap_add P)
  rw [h_eq]
  exact hterm1.add (hneg_lip.locallyLipschitzAt z₀)

/-- General bridge from `LocallyLipschitzAt` + `HasMaximalRankClarkeJacobian` to
`IsLocalLipschitzHomeoAt`, shrinking the domain and codomain balls so both `G` and its inverse
branch `H` are Lipschitz on their respective balls. -/
theorem isLocalLipschitzHomeoAt_of_locallyLipschitzAt_of_hasMaximalRank {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) {G : E → F} {x₀ : E}
    (hG : VariationalAnalysis.LocallyLipschitzAt G x₀)
    (hmax : VariationalAnalysis.HasMaximalRankClarkeJacobian G x₀) :
    IsLocalLipschitzHomeoAt G x₀ := by
  obtain ⟨L, rL, hrL, hGLip⟩ := hG.exists_ball_lipschitzOnWith
  obtain ⟨r₀, hr₀, r'₀, hr'₀, H, _, hinj, hright, hleft, L', hHLip⟩ :=
    hG.clarke_inverse_function hdim hmax
  let r : ℝ := min r₀ rL
  let r' : ℝ := min r'₀ (r / ((L' : ℝ) + 1))
  have hr : 0 < r := lt_min hr₀ hrL
  have hr' : 0 < r' := lt_min hr'₀ (div_pos hr (by positivity))
  have hHG0 : H (G x₀) = x₀ :=
    hleft x₀ (Metric.mem_ball_self hr₀) (Metric.mem_ball_self hr'₀)
  have hright' : ∀ y ∈ Metric.ball (G x₀) r', H y ∈ Metric.ball x₀ r ∧ G (H y) = y := by
    intro y hy
    have hy₀ : y ∈ Metric.ball (G x₀) r'₀ := Metric.ball_subset_ball (min_le_left _ _) hy
    refine ⟨Metric.mem_ball.2 ?_, (hright y hy₀).2⟩
    calc dist (H y) x₀ = dist (H y) (H (G x₀)) := by rw [hHG0]
      _ ≤ (L' : ℝ) * dist y (G x₀) :=
          hHLip.dist_le_mul y hy₀ (G x₀) (Metric.mem_ball_self hr'₀)
      _ ≤ (L' : ℝ) * r' :=
          mul_le_mul_of_nonneg_left (Metric.mem_ball.1 hy).le L'.coe_nonneg
      _ ≤ (L' : ℝ) * (r / ((L' : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) L'.coe_nonneg
      _ < ((L' : ℝ) + 1) * (r / ((L' : ℝ) + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hr (by positivity))
      _ = r := mul_div_cancel₀ r (by positivity)
  refine ⟨r, hr, r', hr', H, L, L', fun y hy ↦ ⟨H y, (hright' y hy).1, (hright' y hy).2⟩,
    hinj.mono (Metric.ball_subset_ball (min_le_left _ _)),
    hGLip.mono (Metric.ball_subset_ball (min_le_right _ _)), hright',
    fun x hx hGx ↦ hleft x (Metric.ball_subset_ball (min_le_left _ _) hx)
      (Metric.ball_subset_ball (min_le_left _ _) hGx),
    hHLip.mono (Metric.ball_subset_ball (min_le_left _ _))⟩

/-- **Implication `(b) \implies (c)` of Theorem `\label{th:sR}`**: under `$C^2$` regularity at
`(xStar, yStar)`, maximal-rank Clarke Jacobian of `P.kojimaMap` implies `P.kojimaMap` is a local
bi-Lipschitz homeomorphism. -/
theorem isLocalLipschitzHomeoAt_kojimaMap_of_hasMaximalRankClarkeJacobian
    {X Y ιH ιG ιh ιg : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [FiniteDimensional ℝ Y]
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {xStar : X} {uStar : ιH → ℝ} {wStar : ιG → ℝ}
    {yStar : Y} {μStar : ιh → ℝ} {ξStar : ιg → ℝ}
    (hobj : ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) (xStar, yStar))
    (hlowerEq : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (xStar, yStar))
    (hlowerIneq : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (xStar, yStar))
    (hupperEq : ∀ j : ιH, ContDiffAt ℝ 2 (P.upperEq j) xStar)
    (hupperIneq : ∀ i : ιG, ContDiffAt ℝ 2 (P.upperIneq i) xStar)
    (hmax : VariationalAnalysis.HasMaximalRankClarkeJacobian P.kojimaMap
      ((xStar, uStar, wStar), (yStar, μStar, ξStar))) :
    IsLocalLipschitzHomeoAt P.kojimaMap ((xStar, uStar, wStar), (yStar, μStar, ξStar)) :=
  isLocalLipschitzHomeoAt_of_locallyLipschitzAt_of_hasMaximalRank rfl
    (locallyLipschitzAt_kojimaMap P hobj hlowerEq hlowerIneq hupperEq hupperIneq) hmax

end ClarkeInverseApplication

/-! ### 2. Main Strong Regularity Theorem (`th:sR`) and Corollaries -/

section MainTheorem

/-- **Theorem `\label{th:sR}`** (Dai and Zhang 2021, `arXiv:2111.05680v1`, Section 4):
at a full KKT point `(x*, u*, v*, y*, \mu*, \lambda*)` with `$C^2$` problem data, setting
`z* = ((x*, u*, v* + G(x*)), (y*, \mu*, \lambda* + g(x*, y*)))`, we have the full chain
`(a) \implies (b) \implies (c) \iff (d)`:
1. `(a) \implies (b)`: Property A implies maximal-rank Clarke Jacobian of `kojimaMap` at `z*`.
2. `(b) \implies (c)`: maximal-rank Clarke Jacobian implies `kojimaMap` is a local bi-Lipschitz
   homeomorphism around `z*`.
3. `(c) \iff (d)`: local bi-Lipschitz homeomorphism of `kojimaMap` at `z*` holds iff strong
   regularity holds for the KKT generalized equation at `(x*, u*, v*, y*, \mu*, \lambda*)`. -/
theorem strong_regularity_characterization {n m : ℕ} {ιH ιG ιh ιg : Type*}
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    {xStar : EuclideanSpace ℝ (Fin n)} {uStar : ιH → ℝ} {vStar : ιG → ℝ}
    {yStar : EuclideanSpace ℝ (Fin m)} {μStar : ιh → ℝ} {lamStar : ιg → ℝ}
    (hobj : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.obj p.1 p.2) (xStar, yStar))
    (hlowerEq : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.lowerEq i p.1 p.2) (xStar, yStar))
    (hlowerIneq : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.lowerIneq j p.1 p.2) (xStar, yStar))
    (hupperEq : ∀ j : ιH, ContDiffAt ℝ 2 (P.upperEq j) xStar)
    (hupperIneq : ∀ i : ιG, ContDiffAt ℝ 2 (P.upperIneq i) xStar)
    (hkkt : P.HasFullKKT xStar uStar vStar yStar μStar lamStar) :
    let zStar := ((xStar, uStar, vStar + fun i ↦ P.upperIneq i xStar),
      (yStar, μStar, lamStar + fun j ↦ P.lowerIneq j xStar yStar))
    (P.HasPropertyA xStar uStar vStar yStar μStar lamStar →
      VariationalAnalysis.HasMaximalRankClarkeJacobian P.kojimaMap zStar) ∧
    (VariationalAnalysis.HasMaximalRankClarkeJacobian P.kojimaMap zStar →
      IsLocalLipschitzHomeoAt P.kojimaMap zStar) ∧
    (IsLocalLipschitzHomeoAt P.kojimaMap zStar ↔
      P.IsStronglyRegular ((xStar, uStar, vStar), (yStar, μStar, lamStar))) :=
  ⟨fun hprop ↦ hasMaximalRankClarkeJacobian_kojimaMap_of_hasPropertyA
      P hobj hlowerEq hlowerIneq hupperEq hupperIneq hprop,
   fun hmax ↦ isLocalLipschitzHomeoAt_kojimaMap_of_hasMaximalRankClarkeJacobian
      P hobj hlowerEq hlowerIneq hupperEq hupperIneq hmax,
   isLocalLipschitzHomeoAt_kojimaMap_iff_isStronglyRegular
      P hobj hlowerEq hlowerIneq hupperEq hupperIneq hkkt⟩

/-- Corollary `(a) \implies (c)` of Theorem `\label{th:sR}`: under `$C^2$` regularity,
Property A implies `P.kojimaMap` is a local bi-Lipschitz homeomorphism at `z*`. -/
theorem isLocalLipschitzHomeoAt_kojimaMap_of_hasPropertyA {n m : ℕ} {ιH ιG ιh ιg : Type*}
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    {xStar : EuclideanSpace ℝ (Fin n)} {uStar : ιH → ℝ} {vStar : ιG → ℝ}
    {yStar : EuclideanSpace ℝ (Fin m)} {μStar : ιh → ℝ} {lamStar : ιg → ℝ}
    (hobj : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.obj p.1 p.2) (xStar, yStar))
    (hlowerEq : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.lowerEq i p.1 p.2) (xStar, yStar))
    (hlowerIneq : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.lowerIneq j p.1 p.2) (xStar, yStar))
    (hupperEq : ∀ j : ιH, ContDiffAt ℝ 2 (P.upperEq j) xStar)
    (hupperIneq : ∀ i : ιG, ContDiffAt ℝ 2 (P.upperIneq i) xStar)
    (hprop : P.HasPropertyA xStar uStar vStar yStar μStar lamStar) :
    IsLocalLipschitzHomeoAt P.kojimaMap ((xStar, uStar, vStar + fun i ↦ P.upperIneq i xStar),
      (yStar, μStar, lamStar + fun j ↦ P.lowerIneq j xStar yStar)) :=
  isLocalLipschitzHomeoAt_kojimaMap_of_hasMaximalRankClarkeJacobian P hobj hlowerEq hlowerIneq
    hupperEq hupperIneq (hasMaximalRankClarkeJacobian_kojimaMap_of_hasPropertyA P hobj hlowerEq
      hlowerIneq hupperEq hupperIneq hprop)

/-- Corollary `(a) \implies (d)` of Theorem `\label{th:sR}`: under `$C^2$` regularity,
Property A implies strong regularity of the KKT generalized equation. -/
theorem isStronglyRegular_of_hasPropertyA {n m : ℕ} {ιH ιG ιh ιg : Type*}
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    {xStar : EuclideanSpace ℝ (Fin n)} {uStar : ιH → ℝ} {vStar : ιG → ℝ}
    {yStar : EuclideanSpace ℝ (Fin m)} {μStar : ιh → ℝ} {lamStar : ιg → ℝ}
    (hobj : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.obj p.1 p.2) (xStar, yStar))
    (hlowerEq : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.lowerEq i p.1 p.2) (xStar, yStar))
    (hlowerIneq : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.lowerIneq j p.1 p.2) (xStar, yStar))
    (hupperEq : ∀ j : ιH, ContDiffAt ℝ 2 (P.upperEq j) xStar)
    (hupperIneq : ∀ i : ιG, ContDiffAt ℝ 2 (P.upperIneq i) xStar)
    (hprop : P.HasPropertyA xStar uStar vStar yStar μStar lamStar) :
    P.IsStronglyRegular ((xStar, uStar, vStar), (yStar, μStar, lamStar)) :=
  isStronglyRegular_of_isLocalLipschitzHomeoAt_kojimaMap P hobj hlowerEq hlowerIneq hupperEq
    hupperIneq ⟨hprop.1, hprop.2.2.1.1⟩
    (isLocalLipschitzHomeoAt_kojimaMap_of_hasPropertyA P hobj hlowerEq hlowerIneq hupperEq
      hupperIneq hprop)

/-- Under `$C^2$` regularity and `HasUpperJUC`, all four strong regularity properties `(a)`–`(d)` of
Theorem `\label{th:sR}` hold simultaneously. -/
theorem strongRegularity_of_hasUpperJUC {n m : ℕ} {ιH ιG ιh ιg : Type*}
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    {xStar : EuclideanSpace ℝ (Fin n)} {uStar : ιH → ℝ} {vStar : ιG → ℝ}
    {yStar : EuclideanSpace ℝ (Fin m)} {μStar : ιh → ℝ} {lamStar : ιg → ℝ}
    (hobj : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.obj p.1 p.2) (xStar, yStar))
    (hlowerEq : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.lowerEq i p.1 p.2) (xStar, yStar))
    (hlowerIneq : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.lowerIneq j p.1 p.2) (xStar, yStar))
    (hupperEq : ∀ j : ιH, ContDiffAt ℝ 2 (P.upperEq j) xStar)
    (hupperIneq : ∀ i : ιG, ContDiffAt ℝ 2 (P.upperIneq i) xStar)
    (hjuc : P.HasUpperJUC xStar uStar vStar yStar μStar lamStar) :
    let zStar := ((xStar, uStar, vStar + fun i ↦ P.upperIneq i xStar),
      (yStar, μStar, lamStar + fun j ↦ P.lowerIneq j xStar yStar))
    P.HasPropertyA xStar uStar vStar yStar μStar lamStar ∧
    VariationalAnalysis.HasMaximalRankClarkeJacobian P.kojimaMap zStar ∧
    IsLocalLipschitzHomeoAt P.kojimaMap zStar ∧
    P.IsStronglyRegular ((xStar, uStar, vStar), (yStar, μStar, lamStar)) := by
  have hprop := ConstrainedMinimax.HasUpperJUC.hasPropertyA P hjuc
  have hmax := hasMaximalRankClarkeJacobian_kojimaMap_of_hasPropertyA P hobj hlowerEq hlowerIneq
    hupperEq hupperIneq hprop
  have hhomeo := isLocalLipschitzHomeoAt_kojimaMap_of_hasMaximalRankClarkeJacobian P hobj hlowerEq
    hlowerIneq hupperEq hupperIneq hmax
  have hsr := isStronglyRegular_of_isLocalLipschitzHomeoAt_kojimaMap P hobj hlowerEq hlowerIneq
    hupperEq hupperIneq ⟨hjuc.1, hjuc.2.2.2.1.1⟩ hhomeo
  exact ⟨hprop, hmax, hhomeo, hsr⟩

end MainTheorem

/-! ### 3. Positive Non-Vacuity Witnesses (`(2, 2, 1, 1, 1, 1)`) -/

section NonVacuityWitnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev p2 (i : Fin 2) : StrongDual ℝ E2 := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma fderiv_coord2 (i : Fin 2) (x : E2) : fderiv ℝ (fun z : E2 ↦ z i) x = p2 i :=
  (p2 i).hasFDerivAt.fderiv

private lemma fderiv_quad2 (a0 a1 b0 b1 c : ℝ) (x : E2) :
    fderiv ℝ (fun z : E2 ↦ a0 * (z 0) ^ 2 + a1 * (z 1) ^ 2 + b0 * z 0 + b1 * z 1 + c) x =
      (2 * a0 * x 0 + b0) • p2 0 + (2 * a1 * x 1 + b1) • p2 1 := by
  have hsq0 : HasFDerivAt (fun z : E2 ↦ (z 0) ^ 2) ((2 * x 0) • p2 0) x := by
    simpa [pow_one, mul_comm] using (p2 0).hasFDerivAt.pow 2
  have hsq1 : HasFDerivAt (fun z : E2 ↦ (z 1) ^ 2) ((2 * x 1) • p2 1) x := by
    simpa [pow_one, mul_comm] using (p2 1).hasFDerivAt.pow 2
  have hd := (((((hsq0.const_mul a0).fun_add (hsq1.const_mul a1)).fun_add
    ((p2 0).hasFDerivAt.const_mul b0)).fun_add
    ((p2 1).hasFDerivAt.const_mul b1)).fun_add (hasFDerivAt_const c x))
  have hfun : (fun z : E2 ↦ a0 * (z 0) ^ 2 + a1 * (z 1) ^ 2 + b0 * z 0 + b1 * z 1 + c) =
      fun z : E2 ↦ a0 * (z 0) ^ 2 + a1 * (z 1) ^ 2 + b0 * p2 0 z + b1 * p2 1 z + c := rfl
  rw [hfun, hd.fderiv]; ext v; simp; ring

private lemma fderiv2_lin2 (a0 a1 b0 b1 : ℝ) (x : E2) :
    fderiv ℝ (fun z : E2 ↦ (a0 * z 0 + b0) • p2 0 + (a1 * z 1 + b1) • p2 1) x =
      (a0 • p2 0).smulRight (p2 0) + (a1 • p2 1).smulRight (p2 1) := by
  have h0 := (((p2 0).hasFDerivAt.const_mul a0).fun_add
    (hasFDerivAt_const b0 x)).smul_const (p2 0)
  have h1 := (((p2 1).hasFDerivAt.const_mul a1).fun_add
    (hasFDerivAt_const b1 x)).smul_const (p2 1)
  exact (h0.fun_add h1).fderiv.trans (by ext u v; simp)

private lemma hessian_lin2 (f : E2 → ℝ) (a0 a1 b0 b1 : ℝ)
    (hf : ∀ x, fderiv ℝ f x = (a0 * x 0 + b0) • p2 0 + (a1 * x 1 + b1) • p2 1) (x : E2) :
    Optimization.hessianMatrix f x = Matrix.of ![![a0, 0], ![0, a1]] := by
  have h2 : fderiv ℝ (fderiv ℝ f) x =
      (a0 • p2 0).smulRight (p2 0) + (a1 • p2 1).smulRight (p2 1) := by
    rw [show fderiv ℝ f = fun z : E2 ↦ (a0 * z 0 + b0) • p2 0 + (a1 * z 1 + b1) • p2 1 from
      funext hf]
    exact fderiv2_lin2 a0 a1 b0 b1 x
  refine Matrix.ext fun i j ↦ ?_
  rw [Optimization.hessianMatrix_apply, h2]
  fin_cases i <;> fin_cases j <;> simp

private lemma hessian_lin0 (f : E2 → ℝ) (L : StrongDual ℝ E2) (hf : ∀ x, fderiv ℝ f x = L)
    (x : E2) : Optimization.hessianMatrix f x = 0 := by
  ext a b
  rw [Optimization.hessianMatrix_apply, show fderiv ℝ f = fun _ ↦ L from funext hf]
  simp

private lemma linIndep_pair01 {A : Set (Fin 1)} (hA : (0 : Fin 1) ∈ A)
    (g : {j : Fin 1 // j ∈ A} → StrongDual ℝ E2) (hg : ∀ j, g j = p2 1) :
    LinearIndependent ℝ (Sum.elim (fun _ : Fin 1 ↦ p2 0) g) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hval (v : E2) := congr_arg (fun L : StrongDual ℝ E2 ↦ L v) hc
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr, hg,
    add_apply, zero_apply] at hval
  have hc0 : c (.inl 0) = 0 := by
    simpa [EuclideanSpace.single] using hval (EuclideanSpace.single (0 : Fin 2) 1)
  have hc1 : c (.inr ⟨0, hA⟩) = 0 := by
    have hb := hval (EuclideanSpace.single (1 : Fin 2) 1)
    simp only [hc0, zero_smul, zero_apply, zero_add, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, PiLp.proj_apply, EuclideanSpace.single] at hb
    rw [Finset.sum_eq_single ⟨0, hA⟩ (fun s _ hs ↦ absurd (Subtype.ext (Fin.ext (by
      simp [Fin.eq_zero s.1]))) hs) (fun h ↦ absurd (Finset.mem_univ _) h)] at hb
    simpa using hb
  rintro (i | j)
  · rw [Fin.eq_zero i]; exact hc0
  · rw [show j = ⟨0, hA⟩ from Subtype.ext (Fin.eq_zero j.1)]; exact hc1

private lemma pos_id2 {d : E2} (hd : d ≠ 0) :
    0 < d.ofLp ⬝ᵥ (Matrix.of ![![(1 : ℝ), 0], ![0, 1]] *ᵥ d.ofLp) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases h0 : d 0 = 0
  · have h1 : d 1 ≠ 0 := fun h1 ↦ hd (by ext i; fin_cases i <;> [exact h0; exact h1])
    rw [h0]; nlinarith [sq_pos_of_ne_zero h1]
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (d 1)]

private noncomputable def quadMinimax (b₁ : ℝ) : ConstrainedMinimax E2 E2 (Fin 1) (Fin 1) (Fin 1)
    (Fin 1) :=
  ⟨fun x y ↦ (1 / 2 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2) + x 0 + b₁ * x 1 -
      (1 / 2 : ℝ) * ((y 0) ^ 2 + (y 1) ^ 2) + y 0 + y 1,
    fun _ x ↦ x 0, fun _ x ↦ x 1, fun _ _ y ↦ y 0, fun _ _ y ↦ y 1⟩

private lemma quadMinimax_lowerJUC (b₁ : ℝ) :
    (quadMinimax b₁).HasLowerJUC 0 0 (fun _ ↦ -1) (fun _ ↦ 1) := by
  let P := quadMinimax b₁
  let μStar : Fin 1 → ℝ := fun _ ↦ -1
  let lamStar : Fin 1 → ℝ := fun _ ↦ 1
  have hLy : ∀ y : E2, fderiv ℝ (fun y' ↦ P.lagrangian 0 y' μStar lamStar) y =
      (-1 * y 0 + 0) • p2 0 + (-1 * y 1 + 0) • p2 1 := fun y ↦ by
    rw [show (fun y' : E2 ↦ P.lagrangian 0 y' μStar lamStar) = fun y' ↦
        -(1 / 2 : ℝ) * (y' 0) ^ 2 + -(1 / 2 : ℝ) * (y' 1) ^ 2 + 0 * y' 0 + 0 * y' 1 + 0 from
      funext fun y' ↦ by rw [P.lagrangian_apply]; simp [P, quadMinimax, μStar, lamStar]; ring]
    simpa [show (2 : ℝ) * -(1 / 2) = -1 by norm_num] using
      fderiv_quad2 (-(1 / 2)) (-(1 / 2)) 0 0 0 y
  have hLy2 : fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ P.lagrangian 0 z μStar lamStar) y') 0 =
      ((-1 : ℝ) • p2 0).smulRight (p2 0) + ((-1 : ℝ) • p2 1).smulRight (p2 1) := by
    rw [show (fun y' : E2 ↦ fderiv ℝ (fun z ↦ P.lagrangian 0 z μStar lamStar) y') =
      fun y' ↦ (-1 * y' 0 + 0) • p2 0 + (-1 * y' 1 + 0) • p2 1 from funext hLy]
    exact fderiv2_lin2 (-1) (-1) 0 0 0
  refine ⟨⟨⟨fun _ ↦ by simp [quadMinimax], fun _ ↦ by simp [quadMinimax]⟩,
      fun _ ↦ zero_le_one, fun _ ↦ by simp [quadMinimax], by rw [hLy]; simp⟩, ?_, ?_, ?_⟩
  · rw [P.hasLowerLICQ_iff, show (fun i : Fin 1 ↦ fderiv ℝ (P.lowerEq i 0) 0) =
        fun _ ↦ p2 0 from funext fun _ ↦ fderiv_coord2 0 0]
    exact linIndep_pair01 (by simp [P, quadMinimax]) _ fun _ ↦ fderiv_coord2 1 0
  · rw [P.hasLowerStrictCompl_iff]; intro _; dsimp only [P, quadMinimax, lamStar]; norm_num
  · rw [P.hasLowerSSOSC_iff]; intro d _ hd
    rw [hLy2]; simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      PiLp.proj_apply]
    by_cases h0 : d 0 = 0
    · have h1 : d 1 ≠ 0 := fun h1 ↦ hd (by ext i; fin_cases i <;> [exact h0; exact h1])
      rw [h0]; nlinarith [sq_pos_of_ne_zero h1]
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (d 1)]

private lemma quadMinimax_schur_and_upper (b₁ : ℝ) :
    let P := quadMinimax b₁
    (∀ y μ lam x, fderiv ℝ (fun x' ↦ P.lagrangian x' y μ lam) x =
      (1 * x 0 + 1) • p2 0 + (1 * x 1 + b₁) • p2 1) ∧
    (P.schurReducedHessian (P.lowerActiveFinset 0 0) 0 (fun _ ↦ -1)
      (fun _ ↦ -b₁) 0 (fun _ ↦ -1) (fun _ ↦ 1) = Matrix.of ![![(1 : ℝ), 0], ![0, 1]]) ∧
    P.HasUpperLICQ 0 := by
  let P := quadMinimax b₁
  have hLx : ∀ y μ lam x, fderiv ℝ (fun x' ↦ P.lagrangian x' y μ lam) x =
      (1 * x 0 + 1) • p2 0 + (1 * x 1 + b₁) • p2 1 := fun y μ lam x ↦ by
    rw [show (fun x' : E2 ↦ P.lagrangian x' y μ lam) = fun x' ↦ (1 / 2 : ℝ) * (x' 0) ^ 2 +
        (1 / 2 : ℝ) * (x' 1) ^ 2 + 1 * x' 0 + b₁ * x' 1 +
        (-(1 / 2 : ℝ) * ((y 0) ^ 2 + (y 1) ^ 2) + y 0 + y 1 + μ 0 * y 0 - lam 0 * y 1) from
      funext fun x' ↦ by rw [P.lagrangian_apply]; simp [P, quadMinimax]; ring]
    simpa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using fderiv_quad2 (1 / 2) (1 / 2) 1 b₁
      (-(1 / 2 : ℝ) * ((y 0) ^ 2 + (y 1) ^ 2) + y 0 + y 1 + μ 0 * y 0 - lam 0 * y 1) x
  have hcross0 : P.crossBlock (P.lowerActiveFinset 0 0) 0 0 (fun _ ↦ -1) (fun _ ↦ 1) = 0 := by
    have hLy_x : ∀ x' y', fderiv ℝ (fun z ↦ P.lagrangian x' z (fun _ ↦ -1) (fun _ ↦ 1)) y' =
        (-y' 0) • p2 0 + (-y' 1) • p2 1 := fun x' y' ↦ by
      rw [show (fun z : E2 ↦ P.lagrangian x' z (fun _ ↦ -1) (fun _ ↦ 1)) = fun z ↦
          -(1 / 2 : ℝ) * (z 0) ^ 2 + -(1 / 2 : ℝ) * (z 1) ^ 2 + 0 * z 0 + 0 * z 1 +
            ((1 / 2 : ℝ) * ((x' 0) ^ 2 + (x' 1) ^ 2) + x' 0 + b₁ * x' 1) from
        funext fun z ↦ by rw [P.lagrangian_apply]; simp [P, quadMinimax]; ring]
      simpa [show (2 : ℝ) * -(1 / 2) = -1 by norm_num] using fderiv_quad2 (-(1 / 2)) (-(1 / 2))
        0 0 ((1 / 2 : ℝ) * ((x' 0) ^ 2 + (x' 1) ^ 2) + x' 0 + b₁ * x' 1) y'
    rw [P.crossBlock_def]; ext a b; rcases a with j | (i | r)
    · rw [Matrix.fromRows_apply_inl, Matrix.transpose_apply, P.crossHessian_apply]
      simp_rw [hLy_x]; simp
    · rw [Matrix.fromRows_apply_inr, Matrix.fromRows_apply_inl,
        ConstrainedMinimax.jacobianMatrix_apply,
        show (fun z : E2 ↦ P.lowerEq i z 0) = fun _ ↦ 0 from rfl,
        (hasFDerivAt_const (0 : ℝ) (0 : E2)).fderiv]
      simp
    · rw [Matrix.fromRows_apply_inr, Matrix.fromRows_apply_inr, Matrix.neg_apply,
        ConstrainedMinimax.jacobianMatrix_apply,
        show (fun z : E2 ↦ P.lowerIneq r.1 z 0) = fun _ ↦ 0 from rfl,
        (hasFDerivAt_const (0 : ℝ) (0 : E2)).fderiv]
      simp
  have hschur : P.schurReducedHessian (P.lowerActiveFinset 0 0) 0 (fun _ ↦ -1)
      (fun _ ↦ -b₁) 0 (fun _ ↦ -1) (fun _ ↦ 1) = Matrix.of ![![1, 0], ![0, 1]] := by
    rw [P.schurReducedHessian_def, hcross0]
    simp only [Matrix.transpose_zero, Matrix.zero_mul, sub_zero, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    rw [hessian_lin0 (P.upperEq 0) (p2 0) (fderiv_coord2 0) 0,
      hessian_lin0 (P.upperIneq 0) (p2 1) (fderiv_coord2 1) 0, smul_zero, smul_zero,
      add_zero, add_zero]
    exact hessian_lin2 _ 1 1 1 b₁ (hLx 0 (fun _ ↦ -1) (fun _ ↦ 1)) 0
  have hlicq : P.HasUpperLICQ 0 := by
    rw [P.hasUpperLICQ_iff, show (fun j : Fin 1 ↦ fderiv ℝ (P.upperEq j) 0) =
      fun _ ↦ p2 0 from funext fun _ ↦ fderiv_coord2 0 0]
    exact linIndep_pair01 (by simp [P, quadMinimax]) _ fun _ ↦ fderiv_coord2 1 0
  exact ⟨hLx, hschur, hlicq⟩

private lemma quadMinimax_contDiff (b₁ : ℝ) :
    ContDiff ℝ 2 (fun p : E2 × E2 ↦ (quadMinimax b₁).obj p.1 p.2) ∧
    (∀ j, ContDiff ℝ 2 ((quadMinimax b₁).upperEq j)) ∧
    (∀ i, ContDiff ℝ 2 ((quadMinimax b₁).upperIneq i)) ∧
    (∀ i, ContDiff ℝ 2 (fun p : E2 × E2 ↦ (quadMinimax b₁).lowerEq i p.1 p.2)) ∧
    (∀ j, ContDiff ℝ 2 (fun p : E2 × E2 ↦ (quadMinimax b₁).lowerIneq j p.1 p.2)) := by
  have hx0 : ContDiff ℝ 2 (fun p : E2 × E2 ↦ p.1 0) := (p2 0).contDiff.comp contDiff_fst
  have hx1 : ContDiff ℝ 2 (fun p : E2 × E2 ↦ p.1 1) := (p2 1).contDiff.comp contDiff_fst
  have hy0 : ContDiff ℝ 2 (fun p : E2 × E2 ↦ p.2 0) := (p2 0).contDiff.comp contDiff_snd
  have hy1 : ContDiff ℝ 2 (fun p : E2 × E2 ↦ p.2 1) := (p2 1).contDiff.comp contDiff_snd
  refine ⟨((((((contDiff_const.mul ((hx0.pow 2).add (hx1.pow 2))).add hx0).add
      (contDiff_const.mul hx1)).sub (contDiff_const.mul ((hy0.pow 2).add (hy1.pow 2)))).add
      hy0).add hy1),
    fun _ ↦ (p2 0).contDiff, fun _ ↦ (p2 1).contDiff, fun _ ↦ hy0, fun _ ↦ hy1⟩

/-- **Positive non-vacuity witness for `\label{th1}` and `\label{th:sR}`** in positive
dimensions `(2, 2, 1, 1, 1, 1)`: exhibits a concrete quadratic problem `P`, a `$C^2$` perturbation
`Ppert` around `0`, and active upper/lower multipliers satisfying `IsLocalC2Perturbation`,
`HasUpperJUC`, `$C^1$` stability (`exists_c1_stability_of_hasUpperJUC`), and all strong regularity
properties (`strongRegularity_of_hasUpperJUC`). -/
theorem witness_stability_hasUpperJUC_c2Perturbation :
    ∃ (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (Fin 1) (Fin 1) (Fin 1) (Fin 1))
      (Ppert : ℝ → ConstrainedMinimax (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (Fin 1) (Fin 1) (Fin 1) (Fin 1))
      (xStar : EuclideanSpace ℝ (Fin 2)) (uStar vStar : Fin 1 → ℝ)
      (yStar : EuclideanSpace ℝ (Fin 2)) (μStar lamStar : Fin 1 → ℝ),
      IsLocalC2Perturbation P Ppert xStar yStar (0 : ℝ) univ univ univ ∧
      P.HasUpperJUC xStar uStar vStar yStar μStar lamStar ∧
      (let zStar := ((xStar, uStar, vStar + fun i ↦ P.upperIneq i xStar),
          (yStar, μStar, lamStar + fun j ↦ P.lowerIneq j xStar yStar));
        P.HasPropertyA xStar uStar vStar yStar μStar lamStar ∧
        VariationalAnalysis.HasMaximalRankClarkeJacobian P.kojimaMap zStar ∧
        IsLocalLipschitzHomeoAt P.kojimaMap zStar ∧
        P.IsStronglyRegular ((xStar, uStar, vStar), (yStar, μStar, lamStar))) ∧
      (∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ),
        ∃ x : ℝ → EuclideanSpace ℝ (Fin 2), ∃ u v : ℝ → Fin 1 → ℝ,
        ∃ y : ℝ → EuclideanSpace ℝ (Fin 2), ∃ μ lam : ℝ → Fin 1 → ℝ,
          x 0 = xStar ∧ u 0 = uStar ∧ v 0 = vStar ∧ y 0 = yStar ∧ μ 0 = μStar ∧ lam 0 = lamStar ∧
          ∀ θ ∈ Metric.ball (0 : ℝ) δ,
            ((x θ, u θ, v θ), (y θ, μ θ, lam θ)) ∈
              Metric.ball ((xStar, uStar, vStar), (yStar, μStar, lamStar)) ε ∧
            (Ppert θ).HasFullKKT (x θ) (u θ) (v θ) (y θ) (μ θ) (lam θ) ∧
            (Ppert θ).HasUpperJUC (x θ) (u θ) (v θ) (y θ) (μ θ) (lam θ) ∧
            (Ppert θ).IsLocalMinimax (x θ) (y θ) ∧
            (Ppert θ).upperActive (x θ) = P.upperActive xStar ∧
            (Ppert θ).lowerActive (x θ) (y θ) = P.lowerActive xStar yStar ∧
            ∀ x' u' v' y' μ' lam',
              ((x', u', v'), (y', μ', lam')) ∈
                Metric.ball ((xStar, uStar, vStar), (yStar, μStar, lamStar)) ε →
              (Ppert θ).HasFullKKT x' u' v' y' μ' lam' →
              x' = x θ ∧ u' = u θ ∧ v' = v θ ∧ y' = y θ ∧ μ' = μ θ ∧ lam' = lam θ) := by
  let P := quadMinimax (-1)
  let Ppert : ℝ → ConstrainedMinimax E2 E2 (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
    fun θ ↦ quadMinimax (θ - 1)
  let uStar : Fin 1 → ℝ := fun _ ↦ -1
  let vStar : Fin 1 → ℝ := fun _ ↦ 1
  let μStar : Fin 1 → ℝ := fun _ ↦ -1
  let lamStar : Fin 1 → ℝ := fun _ ↦ 1
  obtain ⟨hLx, hschur, hlicq⟩ := quadMinimax_schur_and_upper (-1)
  have hlow := quadMinimax_lowerJUC (-1)
  have hkkt : P.HasUpperKKT 0 uStar vStar 0 μStar lamStar :=
    ⟨⟨fun _ ↦ by simp [P, quadMinimax], fun _ ↦ by simp [P, quadMinimax]⟩,
     fun _ ↦ zero_le_one, fun _ ↦ by simp [P, quadMinimax],
      by
       rw [hLx]
       simp only [Fin.sum_univ_one]
       rw [show P.upperEq 0 = fun z : E2 ↦ z 0 from rfl,
         show P.upperIneq 0 = fun z : E2 ↦ z 1 from rfl, fderiv_coord2, fderiv_coord2]
       simp [uStar, vStar]⟩
  have hschur' : P.schurReducedHessian (P.lowerActiveFinset 0 0) 0 uStar vStar 0 μStar lamStar =
      Matrix.of ![![(1 : ℝ), 0], ![0, 1]] := by
    simpa [uStar, vStar, μStar, lamStar] using hschur
  have hjuc : P.HasUpperJUC 0 uStar vStar 0 μStar lamStar :=
    ⟨hkkt, hlicq, fun _ _ ↦ by simp [P, quadMinimax, vStar], hlow, fun d _ hd ↦ by
      change 0 < d.ofLp ⬝ᵥ (P.schurReducedHessian (P.lowerActiveFinset 0 0)
        0 uStar vStar 0 μStar lamStar *ᵥ d.ofLp)
      exact hschur' ▸ pos_id2 hd⟩
  have hx0c : ContDiff ℝ 2 (fun p : E2 × E2 × ℝ ↦ p.1 0) :=
    (p2 0).contDiff.comp contDiff_fst
  have hx1c : ContDiff ℝ 2 (fun p : E2 × E2 × ℝ ↦ p.1 1) :=
    (p2 1).contDiff.comp contDiff_fst
  have hy0c : ContDiff ℝ 2 (fun p : E2 × E2 × ℝ ↦ p.2.1 0) :=
    (p2 0).contDiff.comp (contDiff_fst.comp contDiff_snd)
  have hy1c : ContDiff ℝ 2 (fun p : E2 × E2 × ℝ ↦ p.2.1 1) :=
    (p2 1).contDiff.comp (contDiff_fst.comp contDiff_snd)
  have hθc : ContDiff ℝ 2 (fun p : E2 × E2 × ℝ ↦ p.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hobj_pert : ContDiff ℝ 2
      (fun p : E2 × E2 × ℝ ↦ (Ppert p.2.2).obj p.1 p.2.1) :=
    (((((contDiff_const.mul ((hx0c.pow 2).add (hx1c.pow 2))).add hx0c).add
      ((hθc.sub contDiff_const).mul hx1c)).sub
      (contDiff_const.mul ((hy0c.pow 2).add (hy1c.pow 2)))).add hy0c).add hy1c
  have hpert : IsLocalC2Perturbation P Ppert 0 0 (0 : ℝ) univ univ univ :=
    ⟨isOpen_univ, isOpen_univ, isOpen_univ, mem_univ _, mem_univ _, mem_univ _,
     by simp [P, Ppert], hobj_pert.contDiffOn,
     fun _ ↦ hy0c.contDiffOn, fun _ ↦ hy1c.contDiffOn,
     fun _ ↦ ((p2 0).contDiff.comp contDiff_fst).contDiffOn,
     fun _ ↦ ((p2 1).contDiff.comp contDiff_fst).contDiffOn⟩
  obtain ⟨hcd_obj, hcd_H, hcd_G, hcd_h, hcd_g⟩ := quadMinimax_contDiff (-1)
  have hsr := strongRegularity_of_hasUpperJUC P hcd_obj.contDiffAt
    (fun i ↦ (hcd_h i).contDiffAt) (fun j ↦ (hcd_g j).contDiffAt)
    (fun j ↦ (hcd_H j).contDiffAt) (fun i ↦ (hcd_G i).contDiffAt) hjuc
  obtain ⟨δ, hδ, ε, hε, -, -, -, x, u, v, y, μ, lam, hx0, hu0, hv0, hy0, hμ0, hlam0, hbranch⟩ :=
    exists_c1_stability_of_hasUpperJUC P Ppert hpert hjuc
  refine ⟨P, Ppert, 0, uStar, vStar, 0, μStar, lamStar, hpert, hjuc, hsr,
    δ, hδ, ε, hε, x, u, v, y, μ, lam, hx0, hu0, hv0, hy0, hμ0, hlam0, fun θ hθ ↦ ?_⟩
  obtain ⟨hmem, -, -, -, -, -, -, hf, hj, hm, hua, hla, huniq⟩ := hbranch θ hθ
  exact ⟨hmem, hf, hj, hm, hua, hla, huniq⟩

/-- **Positive non-vacuity witness for Property A without upper strict complementarity** in
positive dimensions `(2, 2, 1, 1, 1, 1)`: exhibits a `$C^2$` minimax problem where
`HasUpperStrictCompl` (and hence `HasUpperJUC`) fails because an active upper inequality
multiplier vanishes (`v* = 0, G(x*) = 0`), yet `IsLocalMinimax`, `HasPropertyA`, and all
conclusions of Theorem `\label{th:sR}` (`HasMaximalRankClarkeJacobian`, `IsLocalLipschitzHomeoAt`,
`IsStronglyRegular`) still hold. -/
theorem witness_propertyA_without_upperStrictCompl :
    ∃ (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (Fin 1) (Fin 1) (Fin 1) (Fin 1))
      (xStar : EuclideanSpace ℝ (Fin 2)) (uStar vStar : Fin 1 → ℝ)
      (yStar : EuclideanSpace ℝ (Fin 2)) (μStar lamStar : Fin 1 → ℝ),
      ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        P.obj p.1 p.2) ∧
      (∀ j, ContDiff ℝ 2 (P.upperEq j)) ∧ (∀ i, ContDiff ℝ 2 (P.upperIneq i)) ∧
      (∀ i, ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        P.lowerEq i p.1 p.2)) ∧
      (∀ j, ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        P.lowerIneq j p.1 p.2)) ∧
      P.IsLocalMinimax xStar yStar ∧
      ¬ P.HasUpperStrictCompl xStar vStar ∧
      ¬ P.HasUpperJUC xStar uStar vStar yStar μStar lamStar ∧
      P.HasPropertyA xStar uStar vStar yStar μStar lamStar ∧
      (let zStar := ((xStar, uStar, vStar + fun i ↦ P.upperIneq i xStar),
          (yStar, μStar, lamStar + fun j ↦ P.lowerIneq j xStar yStar));
        VariationalAnalysis.HasMaximalRankClarkeJacobian P.kojimaMap zStar ∧
        IsLocalLipschitzHomeoAt P.kojimaMap zStar ∧
        P.IsStronglyRegular ((xStar, uStar, vStar), (yStar, μStar, lamStar))) := by
  let P := quadMinimax 0
  let uStar : Fin 1 → ℝ := fun _ ↦ -1
  let vStar : Fin 1 → ℝ := fun _ ↦ 0
  let μStar : Fin 1 → ℝ := fun _ ↦ -1
  let lamStar : Fin 1 → ℝ := fun _ ↦ 1
  obtain ⟨hLx, hschur, hlicq⟩ := quadMinimax_schur_and_upper 0
  have hlow := quadMinimax_lowerJUC 0
  have hkkt : P.HasUpperKKT 0 uStar vStar 0 μStar lamStar :=
    ⟨⟨fun _ ↦ by simp [P, quadMinimax], fun _ ↦ by simp [P, quadMinimax]⟩,
     fun _ ↦ le_rfl, fun _ ↦ by simp [vStar],
     by
       rw [hLx]
       simp only [Fin.sum_univ_one]
       rw [show P.upperEq 0 = fun z : E2 ↦ z 0 from rfl,
         show P.upperIneq 0 = fun z : E2 ↦ z 1 from rfl, fderiv_coord2, fderiv_coord2]
       simp [uStar, vStar]⟩
  have hno_sc : ¬ P.HasUpperStrictCompl 0 vStar := fun h ↦ by
    have h0 := h 0 (by simp [P, quadMinimax])
    simp [P, quadMinimax, vStar] at h0
  have hno_juc : ¬ P.HasUpperJUC 0 uStar vStar 0 μStar lamStar := fun h ↦ hno_sc h.2.2.1
  have hschur' : P.schurReducedHessian (P.lowerActiveFinset 0 0) 0 uStar vStar 0 μStar lamStar =
      Matrix.of ![![(1 : ℝ), 0], ![0, 1]] := by
    simpa [uStar, vStar, μStar, lamStar] using hschur
  have hprop : P.HasPropertyA 0 uStar vStar 0 μStar lamStar :=
    ⟨hkkt, hlicq, hlow, fun d _ hd ↦ by
      change 0 < d.ofLp ⬝ᵥ (P.schurReducedHessian (P.lowerActiveFinset 0 0)
        0 uStar vStar 0 μStar lamStar *ᵥ d.ofLp)
      exact hschur' ▸ pos_id2 hd⟩
  obtain ⟨hcd_obj, hcd_H, hcd_G, hcd_h, hcd_g⟩ := quadMinimax_contDiff 0
  have hmin : P.IsLocalMinimax 0 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hmin⟩ :=
      localMinimax_and_quadraticGrowth_of_upperSSOSC P hkkt.1 hlow.1.1 hcd_obj.contDiffAt
        (fun i ↦ (hcd_h i).contDiffAt) (fun j ↦ (hcd_g j).contDiffAt)
        (fun j ↦ (hcd_H j).contDiffAt) (fun i ↦ (hcd_G i).contDiffAt) hlow
        (fun d _ hd ↦ ⟨(uStar, vStar), hkkt, by
          change 0 < d.ofLp ⬝ᵥ (P.schurReducedHessian (P.lowerActiveFinset 0 0)
            0 uStar vStar 0 μStar lamStar *ᵥ d.ofLp)
          exact hschur' ▸ pos_id2 hd⟩)
    exact hmin
  refine ⟨P, 0, uStar, vStar, 0, μStar, lamStar, hcd_obj, hcd_H, hcd_G, hcd_h, hcd_g,
    hmin, hno_sc, hno_juc, hprop, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact hasMaximalRankClarkeJacobian_kojimaMap_of_hasPropertyA P hcd_obj.contDiffAt
      (fun i ↦ (hcd_h i).contDiffAt) (fun j ↦ (hcd_g j).contDiffAt)
      (fun j ↦ (hcd_H j).contDiffAt) (fun i ↦ (hcd_G i).contDiffAt) hprop
  · exact isLocalLipschitzHomeoAt_kojimaMap_of_hasPropertyA P hcd_obj.contDiffAt
      (fun i ↦ (hcd_h i).contDiffAt) (fun j ↦ (hcd_g j).contDiffAt)
      (fun j ↦ (hcd_H j).contDiffAt) (fun i ↦ (hcd_G i).contDiffAt) hprop
  · exact isStronglyRegular_of_hasPropertyA P hcd_obj.contDiffAt
      (fun i ↦ (hcd_h i).contDiffAt) (fun j ↦ (hcd_g j).contDiffAt)
      (fun j ↦ (hcd_H j).contDiffAt) (fun i ↦ (hcd_G i).contDiffAt) hprop

end NonVacuityWitnesses

end Papers.arxiv_2111_05680
