module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Bryukhov, "Potential Vector Fields in R^4 and New Generalizations of the Cauchy-Riemann
System", arXiv:2111.01580 (v2), https://arxiv.org/abs/2111.01580. Original paper copyright (c)
2021 Dmitry Bryukhov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Papers.arxiv_2111_01580.GasptSeparation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Potential Meridional Fields in $\mathbb{R}^4$ and $\alpha$-Meridional Mappings

Section 3 of `arXiv:2111.01580v2`: Vekua-type and meridian half-plane systems, potential meridional
vector fields in $\mathbb{R}^4$, the explicit $4 \times 4$ meridional Jacobian matrix, principal
invariants, characteristic polynomial, eigenvalues, degenerate-point and zero-divergence criteria,
$\alpha$-meridional mappings, and the $\alpha = -2$ Bessel $J_{-3/2}$ modified harmonic model.

## Main declarations
* Meridian systems & lifts: `IsAlphaVekuaMeridAt`, `IsAlphaMeridFieldSysAt`,
  `isAlphaVekuaMeridAt_iff_meridFieldSys`, `meridionalVectorField`,
  `isAxialSymmAt_meridionalVectorField`, `gradient_meridional_eq_meridionalVectorField`,
  `isGASPEAt_iff_meridFieldSys`, `isGASPEAt_iff_vekuaMerid`, `isAlphaAxialCRAt_quatConjVec_iff`,
  `isAlphaAxialFieldAt_meridionalVectorField_iff`.
* Meridional Jacobian, invariants, eigenvalues & degeneracy: `alphaMeridJacobian`,
  `alphaMeridJacobian_isSymm`, `jacobianMatrix_meridionalVectorField_eq`,
  `principalInvariant1_alphaMeridJacobian`–`principalInvariant4_alphaMeridJacobian`,
  `charpoly_alphaMeridJacobian`, `alphaMeridRadicand_eq_add_sq`, `alphaMeridRadicand_nonneg`,
  `isRoot_charpoly_alphaMeridJacobian_iff`, `isRoot_charpoly_meridionalVectorField_iff`,
  `isRoot_charpoly_alphaMeridJacobian_simplified_iff`, `det_alphaMeridJacobian_eq_zero_iff`,
  `isDegeneratePoint_meridionalVectorField_iff`,
  `isDegeneratePoint_of_divergence_meridionalVectorField_eq_zero`.
* $\alpha$-Meridional mappings: `IsAlphaMeridMappingFirstKindOn`, `IsAlphaMeridMappingSecondKindOn`,
  `isAlphaMeridMappingSecondKindOn_quatConjVec_iff`, `meridRadialProfile`,
  `jacobianMatrix_eq_alphaMeridJacobian_of_secondKind`, `isDegeneratePoint_secondKind_iff`,
  `degenerateSet_secondKind_meridionalVectorField`, `positiveOctant4D_open_simplyConnected`,
  `isAlphaMeridMappingFirstKindOn_radial_posOctant`,
  `isAlphaMeridMappingSecondKindOn_radial_posOctant`.
* Modified harmonic ($\alpha = -2$) & Bessel $J_{-3/2}$ model: `isAlphaVekuaMeridAt_neg_two_iff`,
  `isAlphaMeridFieldSysAt_neg_two_iff`, `isGASPEAt_neg_two_iff`, `isConjugateGASPEAt_neg_two_iff`,
  `modifHarmMeridJacobian`, `alphaMeridJacobian_neg_two_eq`,
  `isRoot_charpoly_modifHarmMeridJacobian_iff`, `det_modifHarmMeridJacobian_eq_zero_iff`,
  `isDegeneratePoint_modifHarmMeridField_iff`, `besselModifHarmPotential`, `besselModifHarmV0`,
  `besselModifHarmVRho`, `contDiffAt_besselModifHarmPotential`,
  `isGASPEAt_besselModifHarmPotential`, `partialX0_besselModifHarmPotential`,
  `partialRho_besselModifHarmPotential`, `partialX0_besselModifHarmVRho`,
  `partialRho_besselModifHarmVRho`, `isAlphaMeridFieldSysAt_besselModifHarm`,
  `isAlphaAxialFieldAt_besselModifHarm`, `isRoot_charpoly_besselModifHarm_iff`,
  `isDegeneratePoint_besselModifHarm_iff`, `besselModifHarm_unit_beta_formulas`,
  `isAlphaMeridMappingSecondKindOn_besselModifHarm_posOctant`,
  `partialRho_besselModifHarmPotential_unscaled_counterexample`.

## Source correspondence
Formalizes Section 3 (`\label{A_4^alpha system-meridional}`, `\label{Bryukhov-merid-4}`,
`\label{Jacobian-merid-4}`, Theorem 3.1, Corollaries 3.2–3.3, Remark 3.4, Definition 3.5,
Remark 3.6, `\label{Jacobian-modif-harm-merid-4}`, `\label{modif-harm-merid-lambda-4}`,
Corollaries 3.7–3.8, and the Bessel $J_{-3/2}$ Example) of Dmitry Bryukhov, *Potential Vector
Fields in $\mathbb{R}^4$ and New Generalizations of the Cauchy-Riemann System*,
`arXiv:2111.01580v2`.

## Formalization notes
* In the Section 3 Bessel $J_{-3/2}$ Example (`Bryukhov_arXiv_10_Dec_2021.tex`, lines 1261–1322),
  differentiating $g(x_0, \rho) = e^{\breve{\beta} x_0} \rho^{-3/2} J_{-3/2}(\breve{\beta} \rho)$
  in $\rho$ omits the chain-rule factors $\breve{\beta}$ before $J'_{-3/2}$ and $\breve{\beta}^2$
  before $J''_{-3/2}$ in $V_\rho$, $\partial_{x_0} V_\rho$, $\partial_\rho V_\rho$,
  $\lambda_{0,1}$, $\lambda_{2,3}$, and the degenerate-point equations; they hold literally at
  $\breve{\beta} = 1$ (`besselModifHarm_unit_beta_formulas`) and differ at $\breve{\beta} = 2$,
  $(0, \pi / 2)$ (`partialRho_besselModifHarmPotential_unscaled_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2111_01580

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace Polynomial

/-! ### 1. Vekua-type and meridian half-plane systems and meridional vector fields -/

/-- Meridian Vekua-type system `\label{A_4^alpha system-meridional}` for $(u_0, u_\rho)$ at $p$. -/
def IsAlphaVekuaMeridAt (α : ℝ) (u₀ uρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  p.2 * (partialX0 u₀ p - partialRho uρ p) + (α - 2) * uρ p = 0 ∧ partialRho u₀ p = -partialX0 uρ p

/-- Equivalence unfolding `IsAlphaVekuaMeridAt`. -/
theorem isAlphaVekuaMeridAt_def (α : ℝ) (u₀ uρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    IsAlphaVekuaMeridAt α u₀ uρ p ↔
      p.2 * (partialX0 u₀ p - partialRho uρ p) + (α - 2) * uρ p = 0 ∧
        partialRho u₀ p = -partialX0 uρ p := Iff.rfl

/-- Meridian field system `\label{Bryukhov-merid-4}` for $(V_0, V_\rho)$ at $p = (x_0, \rho)$. -/
def IsAlphaMeridFieldSysAt (α : ℝ) (V₀ Vρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  p.2 * (partialX0 V₀ p + partialRho Vρ p) - (α - 2) * Vρ p = 0 ∧ partialRho V₀ p = partialX0 Vρ p

/-- Equivalence unfolding `IsAlphaMeridFieldSysAt`. -/
theorem isAlphaMeridFieldSysAt_def (α : ℝ) (V₀ Vρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    IsAlphaMeridFieldSysAt α V₀ Vρ p ↔
      p.2 * (partialX0 V₀ p + partialRho Vρ p) - (α - 2) * Vρ p = 0 ∧
        partialRho V₀ p = partialX0 Vρ p := Iff.rfl

/-- Equivalence between `\label{A_4^alpha system-meridional}` and `\label{Bryukhov-merid-4}` under
$(V_0, V_\rho) = (u_0, -u_\rho)$. -/
theorem isAlphaVekuaMeridAt_iff_meridFieldSys (α : ℝ) (u₀ uρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    IsAlphaVekuaMeridAt α u₀ uρ p ↔ IsAlphaMeridFieldSysAt α u₀ (fun q ↦ -uρ q) p := by
  rw [isAlphaVekuaMeridAt_def, isAlphaMeridFieldSysAt_def, partialX0_def (fun q ↦ -uρ q),
    deriv.fun_neg, ← partialX0_def, partialRho_def (fun q ↦ -uρ q), deriv.fun_neg, ← partialRho_def]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Meridional vector field lift $(V_0, V_\rho x_1 / \rho, V_\rho x_2 / \rho, V_\rho x_3 / \rho)$
in $\mathbb{R}^4$. -/
noncomputable def meridionalVectorField (V₀ Vρ : ℝ × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![V₀ (x 0, cylRho x), Vρ (x 0, cylRho x) * (x 1 / cylRho x),
    Vρ (x 0, cylRho x) * (x 2 / cylRho x), Vρ (x 0, cylRho x) * (x 3 / cylRho x)]

/-- Definitional unfolding of `meridionalVectorField`. -/
theorem meridionalVectorField_def (V₀ Vρ : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    meridionalVectorField V₀ Vρ x = WithLp.toLp 2 ![V₀ (x 0, cylRho x),
      Vρ (x 0, cylRho x) * (x 1 / cylRho x), Vρ (x 0, cylRho x) * (x 2 / cylRho x),
      Vρ (x 0, cylRho x) * (x 3 / cylRho x)] := rfl

@[simp] theorem meridionalVectorField_zero (V₀ Vρ : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    meridionalVectorField V₀ Vρ x 0 = V₀ (x 0, cylRho x) := rfl
@[simp] theorem meridionalVectorField_one (V₀ Vρ : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    meridionalVectorField V₀ Vρ x 1 = Vρ (x 0, cylRho x) * (x 1 / cylRho x) := rfl
@[simp] theorem meridionalVectorField_two (V₀ Vρ : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    meridionalVectorField V₀ Vρ x 2 = Vρ (x 0, cylRho x) * (x 2 / cylRho x) := rfl
@[simp] theorem meridionalVectorField_three (V₀ Vρ : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    meridionalVectorField V₀ Vρ x 3 = Vρ (x 0, cylRho x) * (x 3 / cylRho x) := rfl

/-- Spatial component formula for `meridionalVectorField` at every index `m ≠ 0`. -/
theorem meridionalVectorField_pos (V₀ Vρ : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4))
    {m : Fin 4} (hm : m ≠ 0) :
    meridionalVectorField V₀ Vρ x m = Vρ (x 0, cylRho x) * (x m / cylRho x) := by
  fin_cases m <;> first | exact absurd rfl hm | rfl

/-- Every meridional vector field satisfies the axial symmetry relations at every point. -/
theorem isAxialSymmAt_meridionalVectorField (V₀ Vρ : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    IsAxialSymmAt (meridionalVectorField V₀ Vρ) x := by
  change meridionalVectorField V₀ Vρ x 1 * x 2 = meridionalVectorField V₀ Vρ x 2 * x 1 ∧
    meridionalVectorField V₀ Vρ x 1 * x 3 = meridionalVectorField V₀ Vρ x 3 * x 1 ∧
    meridionalVectorField V₀ Vρ x 2 * x 3 = meridionalVectorField V₀ Vρ x 3 * x 2
  simp only [meridionalVectorField_one, meridionalVectorField_two, meridionalVectorField_three]
  exact ⟨by ring, by ring, by ring⟩

/-- Outside the $x_0$-axis, `gradient (fun y ↦ g (y 0, cylRho y)) x` equals
`meridionalVectorField (partialX0 g) (partialRho g) x`. -/
theorem gradient_meridional_eq_meridionalVectorField {g : ℝ × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (hg : DifferentiableAt ℝ g (x 0, cylRho x)) :
    gradient (fun y ↦ g (y 0, cylRho y)) x =
      meridionalVectorField (partialX0 g) (partialRho g) x := by
  obtain ⟨h0, hm, -⟩ := gradient_meridionalPotential hx hg
  ext i; fin_cases i <;> first | simpa using h0 | simpa using hm _ (by decide)

/-- For $C^2$ potential $g$, `IsGASPEAt α g p` iff `\label{Bryukhov-merid-4}` holds for
$(\partial_{x_0} g, \partial_\rho g)$. -/
theorem isGASPEAt_iff_meridFieldSys (α : ℝ) {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hg : ContDiffAt ℝ 2 g p) :
    IsGASPEAt α g p ↔ IsAlphaMeridFieldSysAt α (partialX0 g) (partialRho g) p := by
  rw [isGASPEAt_def, isAlphaMeridFieldSysAt_def]
  exact ⟨fun h ↦ ⟨h, (partialX0_partialRho_comm hg).symm⟩, fun h ↦ h.1⟩

/-- For $C^2$ potential $g$, `IsGASPEAt α g p` iff `\label{A_4^alpha system-meridional}` holds for
$(\partial_{x_0} g, -\partial_\rho g)$. -/
theorem isGASPEAt_iff_vekuaMerid (α : ℝ) {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hg : ContDiffAt ℝ 2 g p) :
    IsGASPEAt α g p ↔ IsAlphaVekuaMeridAt α (partialX0 g) (fun q ↦ -partialRho g q) p := by
  rw [isAlphaVekuaMeridAt_iff_meridFieldSys, show (fun q ↦ - -partialRho g q) = partialRho g from
    funext fun _ ↦ neg_neg _]
  exact isGASPEAt_iff_meridFieldSys α hg

/-- Equivalence between $(A_4^\alpha)$ for $\overline{V}$ and `IsAlphaAxialFieldAt α V x`. -/
theorem isAlphaAxialCRAt_quatConjVec_iff (α : ℝ)
    (V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) (x : EuclideanSpace ℝ (Fin 4)) :
    IsAlphaAxialCRAt α (fun y ↦ quatConjVec (V y)) x ↔ IsAlphaAxialFieldAt α V x := by
  have h0 : (fun y ↦ quatConjVec (V y) 0) = fun y ↦ V y 0 := rfl
  have hpos : ∀ {m : Fin 4}, m ≠ 0 → (fun y ↦ quatConjVec (V y) m) = fun y ↦ -V y m :=
    fun hm ↦ funext fun y ↦ quatConjVec_coord_pos (V y) hm
  have hdiv : (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) *
        (partialDeriv (fun y ↦ quatConjVec (V y) 0) 0 x -
          partialDeriv (fun y ↦ quatConjVec (V y) 1) 1 x -
          partialDeriv (fun y ↦ quatConjVec (V y) 2) 2 x -
          partialDeriv (fun y ↦ quatConjVec (V y) 3) 3 x) +
      α * (x 1 * quatConjVec (V x) 1 + x 2 * quatConjVec (V x) 2 + x 3 * quatConjVec (V x) 3) =
      (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * divergence V x -
        α * (x 1 * V x 1 + x 2 * V x 2 + x 3 * V x 3) := by
    rw [h0, hpos (by decide), hpos (by decide), hpos (by decide), partialDeriv_neg,
      partialDeriv_neg, partialDeriv_neg, divergence_def, Fin.sum_univ_four, quatConjVec_one,
      quatConjVec_two, quatConjVec_three]; ring
  constructor
  · rintro ⟨heq, h0m, hlm⟩; refine ⟨by linarith, fun l m ↦ ?_⟩
    by_cases hl : l = 0 <;> by_cases hm : m = 0
    · subst hl; subst hm; rfl
    · subst hl; have hc := h0m m hm; rw [h0, hpos hm, partialDeriv_neg, neg_neg] at hc; exact hc
    · subst hm; have hc := h0m l hl; rw [h0, hpos hl, partialDeriv_neg, neg_neg] at hc
      exact hc.symm
    · have hc := hlm l m hl hm; rw [hpos hl, hpos hm, partialDeriv_neg, partialDeriv_neg] at hc
      exact neg_inj.mp hc
  · rintro ⟨heq, hcurl⟩
    exact ⟨by linarith, fun m hm ↦ by rw [h0, hpos hm, partialDeriv_neg, neg_neg]; exact hcurl 0 m,
      fun l m hl hm ↦ by rw [hpos hl, hpos hm, partialDeriv_neg, partialDeriv_neg, hcurl l m]⟩

private lemma hasFDerivAt_meridComp {f : ℝ × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : 0 < cylRho x) (hf : DifferentiableAt ℝ f (x 0, cylRho x)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ f (y 0, cylRho y))
      (partialX0 f (x 0, cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        partialRho f (x 0, cylRho x) • ((x 1 / cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) 1 +
          (x 2 / cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) 2 +
          (x 3 / cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) 3)) x := by
  let P (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  let Lρ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    (x 1 / cylRho x) • P 1 + (x 2 / cylRho x) • P 2 + (x 3 / cylRho x) • P 3
  have hcomp := hf.hasFDerivAt.comp x (hasFDerivAt_meridionalMap hx)
  have hclm : (fderiv ℝ f (x 0, cylRho x)).comp ((P 0).prod Lρ) =
      partialX0 f (x 0, cylRho x) • P 0 + partialRho f (x 0, cylRho x) • Lρ := by
    ext v; have hv : ((P 0 v, Lρ v) : ℝ × ℝ) = P 0 v • (1, 0) + Lρ v • (0, 1) := by ext <;> simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
      smul_apply, smul_eq_mul]; conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, ← partialX0_eq_fderiv hf, ← partialRho_eq_fderiv hf,
      smul_eq_mul, smul_eq_mul, mul_comm (P 0 v), mul_comm (Lρ v)]
  exact hclm ▸ hcomp

private lemma partialDeriv_meridionalVectorField_zero {V₀ Vρ : ℝ × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (hV₀ : DifferentiableAt ℝ V₀ (x 0, cylRho x)) (m : Fin 4) :
    partialDeriv (fun y ↦ meridionalVectorField V₀ Vρ y 0) m x =
      if m = 0 then partialX0 V₀ (x 0, cylRho x)
      else partialRho V₀ (x 0, cylRho x) * (x m / cylRho x) := by
  change partialDeriv (fun y ↦ V₀ (y 0, cylRho y)) m x = _
  rw [partialDeriv_of_hasFDerivAt (hasFDerivAt_meridComp hx hV₀) m]; fin_cases m <;> simp

private lemma partialDeriv_meridionalVectorField_pos {V₀ Vρ : ℝ × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (hVρ : DifferentiableAt ℝ Vρ (x 0, cylRho x)) {l : Fin 4} (hl : l ≠ 0) (m : Fin 4) :
    partialDeriv (fun y ↦ meridionalVectorField V₀ Vρ y l) m x =
      if m = 0 then partialX0 Vρ (x 0, cylRho x) * (x l / cylRho x)
      else if l = m then partialRho Vρ (x 0, cylRho x) * (x l ^ 2 / cylRho x ^ 2) +
        (Vρ (x 0, cylRho x) / cylRho x) * ((cylRho x ^ 2 - x l ^ 2) / cylRho x ^ 2)
      else (partialRho Vρ (x 0, cylRho x) - Vρ (x 0, cylRho x) / cylRho x) *
        (x l * x m / cylRho x ^ 2) := by
  have hinv := (hasDerivAt_inv hx.ne').comp_hasFDerivAt x (hasFDerivAt_cylRho hx)
  have hprod : HasFDerivAt (fun y ↦ Vρ (y 0, cylRho y) * (y l * (cylRho y)⁻¹)) _ x :=
    ((hasFDerivAt_meridComp hx hVρ).mul ((hasFDerivAt_coord l x).mul hinv)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  rw [show (fun y ↦ meridionalVectorField V₀ Vρ y l) = fun y ↦ Vρ (y 0, cylRho y) *
    (y l * (cylRho y)⁻¹) from funext fun y ↦ by rw [meridionalVectorField_pos V₀ Vρ y hl,
      div_eq_mul_inv], partialDeriv_of_hasFDerivAt hprod m]
  simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  fin_cases l <;> fin_cases m <;> first
    | exact absurd rfl hl | (simp [-cylRho_sq]; done)
    | (simp [-cylRho_sq]; field_simp [hx.ne']; done)
    | (simp [-cylRho_sq]; field_simp [hx.ne']; ring)

/-- Reduction of `\label{alpha-axial-isotropic-system-4}` (`IsAlphaAxialFieldAt α`) for a
meridional vector field to `\label{Bryukhov-merid-4}` (`IsAlphaMeridFieldSysAt α`). -/
theorem isAlphaAxialFieldAt_meridionalVectorField_iff (α : ℝ) {V₀ Vρ : ℝ × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (hV₀ : DifferentiableAt ℝ V₀ (x 0, cylRho x)) (hVρ : DifferentiableAt ℝ Vρ (x 0, cylRho x)) :
    IsAlphaAxialFieldAt α (meridionalVectorField V₀ Vρ) x ↔
      IsAlphaMeridFieldSysAt α V₀ Vρ (x 0, cylRho x) := by
  have hsq : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = cylRho x ^ 2 := (cylRho_sq x).symm
  have hdiv : divergence (meridionalVectorField V₀ Vρ) x =
      partialX0 V₀ (x 0, cylRho x) + partialRho Vρ (x 0, cylRho x) +
        2 * Vρ (x 0, cylRho x) / cylRho x := by
    rw [divergence_def, Fin.sum_univ_four, partialDeriv_meridionalVectorField_zero hx hV₀ 0,
      partialDeriv_meridionalVectorField_pos hx hVρ (by decide) 1,
      partialDeriv_meridionalVectorField_pos hx hVρ (by decide) 2,
      partialDeriv_meridionalVectorField_pos hx hVρ (by decide) 3]
    simp only [↓reduceIte, Fin.reduceEq]; field_simp [hx.ne']
    rw [show cylRho x ^ 3 = cylRho x * cylRho x ^ 2 by ring, ← hsq]; ring
  have hdot : x 1 * meridionalVectorField V₀ Vρ x 1 + x 2 * meridionalVectorField V₀ Vρ x 2 +
      x 3 * meridionalVectorField V₀ Vρ x 3 = cylRho x * Vρ (x 0, cylRho x) := by
    simp only [meridionalVectorField_one, meridionalVectorField_two, meridionalVectorField_three]
    field_simp [hx.ne']; linear_combination Vρ (x 0, cylRho x) * hsq
  have hax : (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * divergence (meridionalVectorField V₀ Vρ) x -
      α * (x 1 * meridionalVectorField V₀ Vρ x 1 + x 2 * meridionalVectorField V₀ Vρ x 2 +
        x 3 * meridionalVectorField V₀ Vρ x 3) =
      cylRho x * (cylRho x * (partialX0 V₀ (x 0, cylRho x) + partialRho Vρ (x 0, cylRho x)) -
        (α - 2) * Vρ (x 0, cylRho x)) := by rw [hsq, hdiv, hdot]; field_simp [hx.ne']; ring
  change ((x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * divergence (meridionalVectorField V₀ Vρ) x -
      α * (x 1 * meridionalVectorField V₀ Vρ x 1 + x 2 * meridionalVectorField V₀ Vρ x 2 +
        x 3 * meridionalVectorField V₀ Vρ x 3) = 0 ∧
      IsCurlFreeAt (meridionalVectorField V₀ Vρ) x) ↔ _
  rw [isAlphaMeridFieldSysAt_def, hax]
  constructor
  · rintro ⟨heq, hcurl⟩
    rw [mul_eq_zero, or_iff_right hx.ne'] at heq
    have hne0 : x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ x 3 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hx.ne' (sq_eq_zero_iff.mp (by rw [cylRho_sq, h0.1, h0.2.1, h0.2.2]; ring))
    have h0m : ∀ m : Fin 4, m ≠ 0 → partialRho V₀ (x 0, cylRho x) * (x m / cylRho x) =
        partialX0 Vρ (x 0, cylRho x) * (x m / cylRho x) := fun m hm ↦ by
      have hc := hcurl 0 m; rw [partialDeriv_meridionalVectorField_zero hx hV₀ m,
        partialDeriv_meridionalVectorField_pos hx hVρ hm 0] at hc; simpa [hm] using hc
    rcases hne0 with hx1 | hx2 | hx3 <;>
      exact ⟨heq, mul_right_cancel₀ (div_ne_zero ‹_› hx.ne') (h0m _ (by decide))⟩
  · rintro ⟨heq, hmixed⟩; refine ⟨by rw [heq, mul_zero], fun l m ↦ ?_⟩
    by_cases hl : l = 0 <;> by_cases hm : m = 0
    · subst hl; subst hm; rfl
    · subst hl; rw [partialDeriv_meridionalVectorField_zero hx hV₀ m,
        partialDeriv_meridionalVectorField_pos hx hVρ hm 0, ite_eq_right hm, ite_eq_left rfl,
        hmixed]
    · subst hm; rw [partialDeriv_meridionalVectorField_pos hx hVρ hl 0,
        partialDeriv_meridionalVectorField_zero hx hV₀ l, ite_eq_left rfl, ite_eq_right hl, hmixed]
    · rw [partialDeriv_meridionalVectorField_pos hx hVρ hl m,
        partialDeriv_meridionalVectorField_pos hx hVρ hm l]
      by_cases hlm : l = m
      · subst hlm; simp [hl]
      · simp [hl, hm, hlm, Ne.symm hlm, mul_comm (x l) (x m)]

/-! ### 2. Explicit meridional Jacobian matrix, invariants, eigenvalues, and corollaries -/

/-- Explicit $4 \times 4$ meridional Jacobian matrix `\label{Jacobian-merid-4}`. -/
noncomputable def alphaMeridJacobian (α : ℝ) (Vρ : ℝ × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  let ρ := cylRho x; let p := (x 0, ρ)
  let dV₀ := partialX0 Vρ p; let dVρ := partialRho Vρ p; let q := Vρ p / ρ
  Matrix.of fun l m ↦ match l, m with
    | 0, 0 => -dVρ + q * (α - 2) | 0, 1 | 1, 0 => dV₀ * (x 1 / ρ)
    | 0, 2 | 2, 0 => dV₀ * (x 2 / ρ) | 0, 3 | 3, 0 => dV₀ * (x 3 / ρ)
    | 1, 1 => dVρ * (x 1 ^ 2 / ρ ^ 2) + q * ((x 2 ^ 2 + x 3 ^ 2) / ρ ^ 2)
    | 2, 2 => dVρ * (x 2 ^ 2 / ρ ^ 2) + q * ((x 1 ^ 2 + x 3 ^ 2) / ρ ^ 2)
    | 3, 3 => dVρ * (x 3 ^ 2 / ρ ^ 2) + q * ((x 1 ^ 2 + x 2 ^ 2) / ρ ^ 2)
    | 1, 2 | 2, 1 => (dVρ - q) * (x 1 * x 2 / ρ ^ 2)
    | 1, 3 | 3, 1 => (dVρ - q) * (x 1 * x 3 / ρ ^ 2)
    | 2, 3 | 3, 2 => (dVρ - q) * (x 2 * x 3 / ρ ^ 2)

/-- Definitional unfolding of `alphaMeridJacobian`. -/
theorem alphaMeridJacobian_def (α : ℝ) (Vρ : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    alphaMeridJacobian α Vρ x =
      let ρ := cylRho x; let p := (x 0, ρ)
      let dV₀ := partialX0 Vρ p; let dVρ := partialRho Vρ p; let q := Vρ p / ρ
      Matrix.of fun l m ↦ match l, m with
        | 0, 0 => -dVρ + q * (α - 2) | 0, 1 | 1, 0 => dV₀ * (x 1 / ρ)
        | 0, 2 | 2, 0 => dV₀ * (x 2 / ρ) | 0, 3 | 3, 0 => dV₀ * (x 3 / ρ)
        | 1, 1 => dVρ * (x 1 ^ 2 / ρ ^ 2) + q * ((x 2 ^ 2 + x 3 ^ 2) / ρ ^ 2)
        | 2, 2 => dVρ * (x 2 ^ 2 / ρ ^ 2) + q * ((x 1 ^ 2 + x 3 ^ 2) / ρ ^ 2)
        | 3, 3 => dVρ * (x 3 ^ 2 / ρ ^ 2) + q * ((x 1 ^ 2 + x 2 ^ 2) / ρ ^ 2)
        | 1, 2 | 2, 1 => (dVρ - q) * (x 1 * x 2 / ρ ^ 2)
        | 1, 3 | 3, 1 => (dVρ - q) * (x 1 * x 3 / ρ ^ 2)
        | 2, 3 | 3, 2 => (dVρ - q) * (x 2 * x 3 / ρ ^ 2) := rfl

/-- The explicit meridional Jacobian matrix `\label{Jacobian-merid-4}` is symmetric. -/
theorem alphaMeridJacobian_isSymm (α : ℝ) (Vρ : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (alphaMeridJacobian α Vρ x).IsSymm := by ext l m; fin_cases l <;> fin_cases m <;> rfl

/-- For `0 < cylRho x` and differentiable $(V_0, V_\rho)$ solving `\label{Bryukhov-merid-4}`,
`jacobianMatrix (meridionalVectorField V₀ Vρ) x` equals `alphaMeridJacobian α Vρ x`. -/
theorem jacobianMatrix_meridionalVectorField_eq {α : ℝ} {V₀ Vρ : ℝ × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (hV₀ : DifferentiableAt ℝ V₀ (x 0, cylRho x)) (hVρ : DifferentiableAt ℝ Vρ (x 0, cylRho x))
    (hsys : IsAlphaMeridFieldSysAt α V₀ Vρ (x 0, cylRho x)) :
    jacobianMatrix (meridionalVectorField V₀ Vρ) x = alphaMeridJacobian α Vρ x ∧
      (jacobianMatrix (meridionalVectorField V₀ Vρ) x).IsSymm := by
  obtain ⟨heq1, heq2⟩ := (isAlphaMeridFieldSysAt_def α V₀ Vρ (x 0, cylRho x)).mp hsys
  have h00 : partialX0 V₀ (x 0, cylRho x) =
      -partialRho Vρ (x 0, cylRho x) + (Vρ (x 0, cylRho x) / cylRho x) * (α - 2) := by
    field_simp [hx.ne']; linarith
  have hsq := cylRho_sq x
  have hJ : jacobianMatrix (meridionalVectorField V₀ Vρ) x = alphaMeridJacobian α Vρ x := by
    ext l m; rw [jacobianMatrix_def, Matrix.of_apply, alphaMeridJacobian_def]
    dsimp only; rw [Matrix.of_apply]
    have hfin2 : ∀ h, (⟨2, h⟩ : Fin 4) = 2 := fun _ ↦ rfl
    have hfin3 : ∀ h, (⟨3, h⟩ : Fin 4) = 3 := fun _ ↦ rfl
    by_cases hl : l = 0 <;> by_cases hm : m = 0
    · subst hl; subst hm; rw [partialDeriv_meridionalVectorField_zero hx hV₀ 0]; simp [h00]
    · subst hl; rw [partialDeriv_meridionalVectorField_zero hx hV₀ m, ite_eq_right hm, heq2]
      fin_cases m <;> first | exact absurd rfl hm | rfl
    · subst hm; rw [partialDeriv_meridionalVectorField_pos hx hVρ hl 0, ite_eq_left rfl]
      fin_cases l <;> first | exact absurd rfl hl | rfl
    · rw [partialDeriv_meridionalVectorField_pos hx hVρ hl m, ite_eq_right hm]
      by_cases hlm : l = m
      · subst hlm; rw [ite_eq_left rfl]
        fin_cases l <;>
          first | exact absurd rfl hl | (simp only [Fin.mk_one, hfin2, hfin3]; rw [hsq]; ring)
      · rw [ite_eq_right hlm]
        fin_cases l <;> fin_cases m <;> first
          | exact absurd rfl hl | exact absurd rfl hm | exact absurd rfl hlm
          | (simp only [Fin.mk_one, hfin2, hfin3]; done)
          | (simp only [Fin.mk_one, hfin2, hfin3]; ring)
  exact ⟨hJ, hJ ▸ alphaMeridJacobian_isSymm α Vρ x⟩

private lemma alphaMeridJacobian_invariants_aux {x : EuclideanSpace ℝ (Fin 4)}
    (hx : 0 < cylRho x) (α q b c : ℝ) :
    let ρ := cylRho x
    let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun l m ↦ match l, m with
      | 0, 0 => -c + q * (α - 2) | 0, 1 | 1, 0 => b * (x 1 / ρ)
      | 0, 2 | 2, 0 => b * (x 2 / ρ) | 0, 3 | 3, 0 => b * (x 3 / ρ)
      | 1, 1 => c * (x 1 ^ 2 / ρ ^ 2) + q * ((x 2 ^ 2 + x 3 ^ 2) / ρ ^ 2)
      | 2, 2 => c * (x 2 ^ 2 / ρ ^ 2) + q * ((x 1 ^ 2 + x 3 ^ 2) / ρ ^ 2)
      | 3, 3 => c * (x 3 ^ 2 / ρ ^ 2) + q * ((x 1 ^ 2 + x 2 ^ 2) / ρ ^ 2)
      | 1, 2 | 2, 1 => (c - q) * (x 1 * x 2 / ρ ^ 2) | 1, 3 | 3, 1 => (c - q) * (x 1 * x 3 / ρ ^ 2)
      | 2, 3 | 3, 2 => (c - q) * (x 2 * x 3 / ρ ^ 2)
    principalInvariant1 M = α * q ∧
      principalInvariant2 M = -(b ^ 2 + c ^ 2) + (α - 2) * q * c + (2 * α - 3) * q ^ 2 ∧
      principalInvariant3 M = -2 * q * (b ^ 2 + c ^ 2) + (α - 2) * q ^ 2 * (2 * c + q) ∧
      principalInvariant4 M = -q ^ 2 * (b ^ 2 + c ^ 2) + (α - 2) * q ^ 3 * c := by
  intro ρ M; have hr : ρ ≠ 0 := hx.ne'; have h2 := cylRho_sq x
  have h4 : ρ ^ 4 = (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 2 := by
    rw [show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, h2]
  have h6 : ρ ^ 6 = (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 3 := by
    rw [show ρ ^ 6 = (ρ ^ 2) ^ 3 by ring, h2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [principalInvariant1_def]; simp only [M, Matrix.of_apply]; field_simp [hr]; rw [h2]; ring
  · rw [principalInvariant2_def]; simp only [M, Matrix.of_apply]; field_simp [hr]; rw [h4, h2]; ring
  · rw [principalInvariant3_def]; simp only [M, Matrix.of_apply]; field_simp [hr]; rw [h6, h2]; ring
  · rw [principalInvariant4_def]; simp only [M, Matrix.of_apply]; field_simp [hr]; rw [h6]; ring

/-- First principal invariant $I_{\mathbf{J}(\vec V)} = \alpha V_\rho / \rho$ of
`\label{Jacobian-merid-4}`. -/
theorem principalInvariant1_alphaMeridJacobian (α : ℝ) (Vρ : ℝ × ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    principalInvariant1 (alphaMeridJacobian α Vρ x) = α * (Vρ (x 0, cylRho x) / cylRho x) :=
  (alphaMeridJacobian_invariants_aux hx α (Vρ (x 0, cylRho x) / cylRho x)
    (partialX0 Vρ (x 0, cylRho x)) (partialRho Vρ (x 0, cylRho x))).1

/-- Second principal invariant $II_{\mathbf{J}(\vec V)}$ of `\label{Jacobian-merid-4}`. -/
theorem principalInvariant2_alphaMeridJacobian (α : ℝ) (Vρ : ℝ × ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    principalInvariant2 (alphaMeridJacobian α Vρ x) =
      -(partialX0 Vρ (x 0, cylRho x) ^ 2 + partialRho Vρ (x 0, cylRho x) ^ 2) +
        (α - 2) * (Vρ (x 0, cylRho x) / cylRho x) * partialRho Vρ (x 0, cylRho x) +
        (2 * α - 3) * (Vρ (x 0, cylRho x) / cylRho x) ^ 2 :=
  (alphaMeridJacobian_invariants_aux hx α (Vρ (x 0, cylRho x) / cylRho x)
    (partialX0 Vρ (x 0, cylRho x)) (partialRho Vρ (x 0, cylRho x))).2.1

/-- Third principal invariant $III_{\mathbf{J}(\vec V)}$ of `\label{Jacobian-merid-4}`. -/
theorem principalInvariant3_alphaMeridJacobian (α : ℝ) (Vρ : ℝ × ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    principalInvariant3 (alphaMeridJacobian α Vρ x) = -2 * (Vρ (x 0, cylRho x) / cylRho x) *
        (partialX0 Vρ (x 0, cylRho x) ^ 2 + partialRho Vρ (x 0, cylRho x) ^ 2) +
      (α - 2) * (Vρ (x 0, cylRho x) / cylRho x) ^ 2 *
        (2 * partialRho Vρ (x 0, cylRho x) + Vρ (x 0, cylRho x) / cylRho x) :=
  (alphaMeridJacobian_invariants_aux hx α (Vρ (x 0, cylRho x) / cylRho x)
    (partialX0 Vρ (x 0, cylRho x)) (partialRho Vρ (x 0, cylRho x))).2.2.1

/-- Fourth principal invariant $IV_{\mathbf{J}(\vec V)}$ of `\label{Jacobian-merid-4}`. -/
theorem principalInvariant4_alphaMeridJacobian (α : ℝ) (Vρ : ℝ × ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    principalInvariant4 (alphaMeridJacobian α Vρ x) = -(Vρ (x 0, cylRho x) / cylRho x) ^ 2 *
        (partialX0 Vρ (x 0, cylRho x) ^ 2 + partialRho Vρ (x 0, cylRho x) ^ 2) +
      (α - 2) * (Vρ (x 0, cylRho x) / cylRho x) ^ 3 * partialRho Vρ (x 0, cylRho x) :=
  (alphaMeridJacobian_invariants_aux hx α (Vρ (x 0, cylRho x) / cylRho x)
    (partialX0 Vρ (x 0, cylRho x)) (partialRho Vρ (x 0, cylRho x))).2.2.2

/-- Factored characteristic polynomial of `alphaMeridJacobian α Vρ x` for `0 < cylRho x`. -/
theorem charpoly_alphaMeridJacobian (α : ℝ) (Vρ : ℝ × ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    let q := Vρ (x 0, cylRho x) / cylRho x
    (alphaMeridJacobian α Vρ x).charpoly = (Polynomial.X - Polynomial.C q) ^ 2 *
      (Polynomial.X ^ 2 - Polynomial.C ((α - 2) * q) * Polynomial.X +
        Polynomial.C ((α - 2) * q * partialRho Vρ (x 0, cylRho x) -
          partialX0 Vρ (x 0, cylRho x) ^ 2 - partialRho Vρ (x 0, cylRho x) ^ 2)) := by
  dsimp only
  rw [charpoly_eq_principalInvariants (alphaMeridJacobian_isSymm α Vρ x),
    principalInvariant1_alphaMeridJacobian α Vρ hx, principalInvariant2_alphaMeridJacobian α Vρ hx,
    principalInvariant3_alphaMeridJacobian α Vρ hx, principalInvariant4_alphaMeridJacobian α Vρ hx]
  apply Polynomial.funext; intro t
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]; ring

/-- Completion-of-the-square identity simplifying the eigenvalue radicand into a sum of squares. -/
theorem alphaMeridRadicand_eq_add_sq (α q b c : ℝ) :
    (α - 2) ^ 2 / 4 * q ^ 2 - (α - 2) * q * c + b ^ 2 + c ^ 2 =
      ((α - 2) / 2 * q - c) ^ 2 + b ^ 2 := by ring

/-- Nonnegativity of the eigenvalue radicand of `alphaMeridJacobian`. -/
theorem alphaMeridRadicand_nonneg (α q b c : ℝ) :
    0 ≤ (α - 2) ^ 2 / 4 * q ^ 2 - (α - 2) * q * c + b ^ 2 + c ^ 2 := by
  rw [alphaMeridRadicand_eq_add_sq]; positivity

/-- Exact root characterization for `(alphaMeridJacobian α Vρ x).charpoly` when `0 < cylRho x`. -/
theorem isRoot_charpoly_alphaMeridJacobian_iff (α : ℝ) (Vρ : ℝ × ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) (μ : ℝ) :
    let p := (x 0, cylRho x); let q := Vρ p / cylRho x
    let R := (α - 2) ^ 2 / 4 * q ^ 2 - (α - 2) * q * partialRho Vρ p +
      partialX0 Vρ p ^ 2 + partialRho Vρ p ^ 2
    (alphaMeridJacobian α Vρ x).charpoly.IsRoot μ ↔
      μ = q ∨ μ = (α - 2) / 2 * q + Real.sqrt R ∨ μ = (α - 2) / 2 * q - Real.sqrt R := by
  dsimp only; set p := (x 0, cylRho x); set q := Vρ p / cylRho x
  set R := (α - 2) ^ 2 / 4 * q ^ 2 - (α - 2) * q * partialRho Vρ p +
    partialX0 Vρ p ^ 2 + partialRho Vρ p ^ 2
  have hcp := charpoly_alphaMeridJacobian α Vρ hx; dsimp only at hcp
  rw [Polynomial.IsRoot, hcp]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  have hsq := Real.sq_sqrt (alphaMeridRadicand_nonneg α q (partialX0 Vρ p) (partialRho Vρ p))
  have hquad : μ ^ 2 - (α - 2) * q * μ +
      ((α - 2) * q * partialRho Vρ p - partialX0 Vρ p ^ 2 - partialRho Vρ p ^ 2) =
      (μ - ((α - 2) / 2 * q + Real.sqrt R)) * (μ - ((α - 2) / 2 * q - Real.sqrt R)) := by
    linear_combination hsq
  rw [hquad, mul_eq_zero, sq_eq_zero_iff, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Eigenvalue characterization for `jacobianMatrix (meridionalVectorField V₀ Vρ) x` when
$(V_0, V_\rho)$ solves `\label{Bryukhov-merid-4}` and `0 < cylRho x`. -/
theorem isRoot_charpoly_meridionalVectorField_iff {α : ℝ} {V₀ Vρ : ℝ × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (hV₀ : DifferentiableAt ℝ V₀ (x 0, cylRho x)) (hVρ : DifferentiableAt ℝ Vρ (x 0, cylRho x))
    (hsys : IsAlphaMeridFieldSysAt α V₀ Vρ (x 0, cylRho x)) (μ : ℝ) :
    let p := (x 0, cylRho x); let q := Vρ p / cylRho x
    let R := (α - 2) ^ 2 / 4 * q ^ 2 - (α - 2) * q * partialRho Vρ p +
      partialX0 Vρ p ^ 2 + partialRho Vρ p ^ 2
    (jacobianMatrix (meridionalVectorField V₀ Vρ) x).charpoly.IsRoot μ ↔
      μ = q ∨ μ = (α - 2) / 2 * q + Real.sqrt R ∨ μ = (α - 2) / 2 * q - Real.sqrt R := by
  dsimp only; rw [(jacobianMatrix_meridionalVectorField_eq hx hV₀ hVρ hsys).1]
  exact isRoot_charpoly_alphaMeridJacobian_iff α Vρ hx μ

/-- Simplified radical characterization of the roots of `(alphaMeridJacobian α Vρ x).charpoly`. -/
theorem isRoot_charpoly_alphaMeridJacobian_simplified_iff (α : ℝ) (Vρ : ℝ × ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) (μ : ℝ) :
    let p := (x 0, cylRho x); let q := Vρ p / cylRho x
    let S := Real.sqrt (((α - 2) / 2 * q - partialRho Vρ p) ^ 2 + partialX0 Vρ p ^ 2)
    (alphaMeridJacobian α Vρ x).charpoly.IsRoot μ ↔
      μ = q ∨ μ = (α - 2) / 2 * q + S ∨ μ = (α - 2) / 2 * q - S := by
  dsimp only; have h := isRoot_charpoly_alphaMeridJacobian_iff α Vρ hx μ; dsimp only at h
  rw [h, alphaMeridRadicand_eq_add_sq]

/-- Determinant vanishing criterion for `alphaMeridJacobian α Vρ x` when `0 < cylRho x`. -/
theorem det_alphaMeridJacobian_eq_zero_iff (α : ℝ) (Vρ : ℝ × ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    (alphaMeridJacobian α Vρ x).det = 0 ↔ Vρ (x 0, cylRho x) = 0 ∨
      partialX0 Vρ (x 0, cylRho x) ^ 2 + partialRho Vρ (x 0, cylRho x) ^ 2 -
        (α - 2) * (Vρ (x 0, cylRho x) / cylRho x) * partialRho Vρ (x 0, cylRho x) = 0 := by
  rw [← principalInvariant4_eq_det (alphaMeridJacobian_isSymm α Vρ x),
    principalInvariant4_alphaMeridJacobian α Vρ hx]; set p := (x 0, cylRho x)
  rw [show -(Vρ p / cylRho x) ^ 2 * (partialX0 Vρ p ^ 2 + partialRho Vρ p ^ 2) +
    (α - 2) * (Vρ p / cylRho x) ^ 3 * partialRho Vρ p =
    -((Vρ p / cylRho x) ^ 2 * (partialX0 Vρ p ^ 2 + partialRho Vρ p ^ 2 -
      (α - 2) * (Vρ p / cylRho x) * partialRho Vρ p)) by ring,
    neg_eq_zero, mul_eq_zero, sq_eq_zero_iff, div_eq_zero_iff, or_iff_left hx.ne']

/-- Degenerate-point criterion for `meridionalVectorField V₀ Vρ` solving `\label{Bryukhov-merid-4}`.
-/
theorem isDegeneratePoint_meridionalVectorField_iff {α : ℝ} {V₀ Vρ : ℝ × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (hV₀ : DifferentiableAt ℝ V₀ (x 0, cylRho x)) (hVρ : DifferentiableAt ℝ Vρ (x 0, cylRho x))
    (hsys : IsAlphaMeridFieldSysAt α V₀ Vρ (x 0, cylRho x)) :
    IsDegeneratePoint (meridionalVectorField V₀ Vρ) x ↔ Vρ (x 0, cylRho x) = 0 ∨
      partialX0 Vρ (x 0, cylRho x) ^ 2 + partialRho Vρ (x 0, cylRho x) ^ 2 -
        (α - 2) * (Vρ (x 0, cylRho x) / cylRho x) * partialRho Vρ (x 0, cylRho x) = 0 := by
  change (jacobianMatrix (meridionalVectorField V₀ Vρ) x).det = 0 ↔ _
  rw [(jacobianMatrix_meridionalVectorField_eq hx hV₀ hVρ hsys).1]
  exact det_alphaMeridJacobian_eq_zero_iff α Vρ hx

/-- Zero-divergence degeneracy criterion when $\alpha \neq 0$ and `0 < cylRho x`. -/
theorem isDegeneratePoint_of_divergence_meridionalVectorField_eq_zero {α : ℝ} {V₀ Vρ : ℝ × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hα : α ≠ 0) (hx : 0 < cylRho x)
    (hV₀ : DifferentiableAt ℝ V₀ (x 0, cylRho x)) (hVρ : DifferentiableAt ℝ Vρ (x 0, cylRho x))
    (hsys : IsAlphaMeridFieldSysAt α V₀ Vρ (x 0, cylRho x))
    (hdiv : divergence (meridionalVectorField V₀ Vρ) x = 0) :
    IsDegeneratePoint (meridionalVectorField V₀ Vρ) x := by
  rw [← principalInvariant1_eq_divergence,
    (jacobianMatrix_meridionalVectorField_eq hx hV₀ hVρ hsys).1,
    principalInvariant1_alphaMeridJacobian α Vρ hx, mul_eq_zero, or_iff_right hα,
    div_eq_zero_iff, or_iff_left hx.ne'] at hdiv
  exact (isDegeneratePoint_meridionalVectorField_iff hx hV₀ hVρ hsys).mpr (Or.inl hdiv)

/-! ### 3. Four-dimensional $\alpha$-meridional mappings of the first and second kind -/

/-- Four-dimensional $\alpha$-meridional mapping of the first kind on $\Lambda$. -/
def IsAlphaMeridMappingFirstKindOn (α : ℝ)
    (u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (Λ : Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  IsOpen Λ ∧ IsSimplyConnected Λ ∧ α ≠ 0 ∧ ContDiffOn ℝ 1 u Λ ∧
    ∀ x ∈ Λ, (x 1 ≠ 0 ∧ x 2 ≠ 0 ∧ x 3 ≠ 0) ∧ IsAlphaAxialCRAt α u x ∧ IsAxialSymmAt u x

/-- Equivalence unfolding `IsAlphaMeridMappingFirstKindOn`. -/
theorem isAlphaMeridMappingFirstKindOn_def (α : ℝ)
    (u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (Λ : Set (EuclideanSpace ℝ (Fin 4))) : IsAlphaMeridMappingFirstKindOn α u Λ ↔
    IsOpen Λ ∧ IsSimplyConnected Λ ∧ α ≠ 0 ∧ ContDiffOn ℝ 1 u Λ ∧
      ∀ x ∈ Λ, (x 1 ≠ 0 ∧ x 2 ≠ 0 ∧ x 3 ≠ 0) ∧ IsAlphaAxialCRAt α u x ∧ IsAxialSymmAt u x := Iff.rfl

/-- Four-dimensional $\alpha$-meridional mapping of the second kind on $\Lambda$. -/
def IsAlphaMeridMappingSecondKindOn (α : ℝ)
    (V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (Λ : Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  IsAlphaMeridMappingFirstKindOn α (fun y ↦ quatConjVec (V y)) Λ

/-- Equivalence unfolding `IsAlphaMeridMappingSecondKindOn`. -/
theorem isAlphaMeridMappingSecondKindOn_def (α : ℝ)
    (V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (Λ : Set (EuclideanSpace ℝ (Fin 4))) : IsAlphaMeridMappingSecondKindOn α V Λ ↔
    IsAlphaMeridMappingFirstKindOn α (fun y ↦ quatConjVec (V y)) Λ := Iff.rfl

/-- `quatConjVec ∘ u` is of the second kind on $\Lambda$ iff `u` is of the first kind. -/
@[simp] theorem isAlphaMeridMappingSecondKindOn_quatConjVec_iff (α : ℝ)
    (u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) (Λ : Set (EuclideanSpace ℝ (Fin 4))) :
    IsAlphaMeridMappingSecondKindOn α (fun y ↦ quatConjVec (u y)) Λ ↔
      IsAlphaMeridMappingFirstKindOn α u Λ := by
  simp [isAlphaMeridMappingSecondKindOn_def, quatConjVec_involutive]

/-- Radial slice profile extracted from a vector field `V` along the meridian ray through `x`. -/
noncomputable def meridRadialProfile (V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) (p : ℝ × ℝ) : ℝ :=
  let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2
    ![p.1, p.2 * (x 1 / cylRho x), p.2 * (x 2 / cylRho x), p.2 * (x 3 / cylRho x)]
  (x 1 / cylRho x) * V y 1 + (x 2 / cylRho x) * V y 2 + (x 3 / cylRho x) * V y 3

/-- Definitional unfolding of `meridRadialProfile`. -/
theorem meridRadialProfile_def (V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) (p : ℝ × ℝ) : meridRadialProfile V x p =
    let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2
      ![p.1, p.2 * (x 1 / cylRho x), p.2 * (x 2 / cylRho x), p.2 * (x 3 / cylRho x)]
    (x 1 / cylRho x) * V y 1 + (x 2 / cylRho x) * V y 2 + (x 3 / cylRho x) * V y 3 := rfl

private lemma contDiff_quatConjVec : ContDiff ℝ ⊤ quatConjVec :=
  ({ toFun := quatConjVec
     map_add' := fun a b ↦ by ext i; fin_cases i <;> simp [neg_add_rev, add_comm]
     map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp } :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).toContinuousLinearMap.contDiff

/-- For every second-kind $\alpha$-meridional mapping `V` on $\Lambda$ and $x \in \Lambda$,
`jacobianMatrix V x = alphaMeridJacobian α (meridRadialProfile V x) x`. -/
theorem jacobianMatrix_eq_alphaMeridJacobian_of_secondKind {α : ℝ}
    {V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} {Λ : Set (EuclideanSpace ℝ (Fin 4))}
    (hV : IsAlphaMeridMappingSecondKindOn α V Λ) {x : EuclideanSpace ℝ (Fin 4)} (hxΛ : x ∈ Λ) :
    jacobianMatrix V x = alphaMeridJacobian α (meridRadialProfile V x) x := by
  obtain ⟨hopen, _, _, hC1_u, hpts⟩ := hV; obtain ⟨⟨hx1, hx2, hx3⟩, hCR, _⟩ := hpts x hxΛ
  have hxρ : 0 < cylRho x := by rw [cylRho_def]; exact Real.sqrt_pos.mpr (by positivity)
  have hsq := cylRho_sq x
  have hdiff_V : DifferentiableAt ℝ V x := by
    have hu := (hC1_u.contDiffAt (hopen.mem_nhds hxΛ)).differentiableAt one_ne_zero
    simpa [quatConjVec_involutive] using differentiableAt_quatConjVec_comp hu
  obtain ⟨hdiv_eq, hcurl⟩ := (isAlphaAxialCRAt_quatConjVec_iff α V x).mp hCR
  let q : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ V y 1 / y 1
  have hq_diff : DifferentiableAt ℝ q x := by
    change DifferentiableAt ℝ (fun y ↦ V y 1 * (y 1)⁻¹) x
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).differentiableAt.comp x hdiff_V).mul
      (((hasDerivAt_inv hx1).comp_hasFDerivAt x (hasFDerivAt_coord 1 x)).differentiableAt)
  have hV_eq_q : ∀ y ∈ Λ, ∀ l : Fin 4, l ≠ 0 → V y l = q y * y l := fun y hyΛ l hl ↦ by
    obtain ⟨⟨hy1, _, _⟩, _, hy_ax⟩ := hpts y hyΛ
    obtain ⟨ha12, ha13, -⟩ := isAxialSymmAt_iff_quatConjVec.mp hy_ax
    fin_cases l <;> first
      | exact absurd rfl hl | (dsimp [q]; field_simp [hy1]; done)
      | (dsimp [q]; field_simp [hy1]; linarith)
  have hp_Vl : ∀ {l : Fin 4}, l ≠ 0 → ∀ m : Fin 4, partialDeriv (fun y ↦ V y l) m x =
      partialDeriv q m x * x l + (if m = l then q x else 0) := fun {l} hl m ↦ by
    have hev : (fun y ↦ V y l) =ᶠ[𝓝 x] fun y ↦ q y * y l :=
      Filter.Eventually.mono (hopen.mem_nhds hxΛ) fun y hy ↦ hV_eq_q y hy l hl
    rw [partialDeriv_def, hev.fderiv_eq, ← partialDeriv_def,
      partialDeriv_mul hq_diff (hasFDerivAt_coord l x).differentiableAt m,
      partialDeriv_of_hasFDerivAt (hasFDerivAt_coord l x) m]; fin_cases l <;> fin_cases m <;> simp
  set κ : ℝ := partialDeriv q 1 x / x 1
  have hq_m : ∀ {m : Fin 4}, m ≠ 0 → partialDeriv q m x = κ * x m := fun {m} hm ↦ by
    fin_cases m
    · exact absurd rfl hm
    · dsimp [κ]; exact (div_mul_cancel₀ _ hx1).symm
    · have hc := hcurl 1 2; rw [hp_Vl (by decide) 2, hp_Vl (by decide) 1] at hc
      simp only [Fin.reduceEq, ↓reduceIte, add_zero] at hc; dsimp [κ]; field_simp [hx1]; linarith
    · have hc := hcurl 1 3; rw [hp_Vl (by decide) 3, hp_Vl (by decide) 1] at hc
      simp only [Fin.reduceEq, ↓reduceIte, add_zero] at hc; dsimp [κ]; field_simp [hx1]; linarith
  let u_rad : EuclideanSpace ℝ (Fin 4) :=
    (x 1 / cylRho x) • EuclideanSpace.single 1 1 + (x 2 / cylRho x) • EuclideanSpace.single 2 1 +
      (x 3 / cylRho x) • EuclideanSpace.single 3 1
  let σCLM : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight u_rad
  have hσ_eq : ∀ p : ℝ × ℝ, σCLM p = WithLp.toLp 2
      ![p.1, p.2 * (x 1 / cylRho x), p.2 * (x 2 / cylRho x), p.2 * (x 3 / cylRho x)] :=
    fun p ↦ by ext i; fin_cases i <;> simp [σCLM, u_rad]
  have hσ_at : σCLM (x 0, cylRho x) = x := by
    rw [hσ_eq]; ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hxρ.ne']
  have hprof_ev : meridRadialProfile V x =ᶠ[𝓝 (x 0, cylRho x)] fun p ↦ p.2 * q (σCLM p) := by
    filter_upwards [σCLM.continuous.continuousAt.preimage_mem_nhds
      (hσ_at.symm ▸ hopen.mem_nhds hxΛ)] with p hp
    rw [meridRadialProfile_def]; dsimp only
    rw [← hσ_eq p, hV_eq_q (σCLM p) hp 1 (by decide), hV_eq_q (σCLM p) hp 2 (by decide),
      hV_eq_q (σCLM p) hp 3 (by decide), hσ_eq]; dsimp; field_simp [hxρ.ne']; rw [← hsq]; ring
  have hprof_at : meridRadialProfile V x (x 0, cylRho x) = cylRho x * q x := by
    have h := hprof_ev.self_of_nhds; dsimp only at h; rw [h, hσ_at]
  have hqσ_fderiv : HasFDerivAt (fun p : ℝ × ℝ ↦ q (σCLM p))
      ((fderiv ℝ q x).comp σCLM) (x 0, cylRho x) := by
    have hq_at : HasFDerivAt q (fderiv ℝ q x) (σCLM (x 0, cylRho x)) := by
      rw [hσ_at]; exact hq_diff.hasFDerivAt
    exact hq_at.comp (x 0, cylRho x) σCLM.hasFDerivAt
  have hpx0 : partialX0 (meridRadialProfile V x) (x 0, cylRho x) =
      cylRho x * partialDeriv q 0 x := by
    have hev_t := (by fun_prop : ContinuousAt (fun t : ℝ ↦ (t, cylRho x)) (x 0)).eventually hprof_ev
    have hd_slice := HasDerivAt.prodMk (hasDerivAt_id' (x 0)) (hasDerivAt_const (x 0) (cylRho x))
    have hd_q : HasDerivAt (fun t ↦ cylRho x * q (σCLM (t, cylRho x)))
        (cylRho x * ((fderiv ℝ q x).comp σCLM) (1, 0)) (x 0) :=
      ((hqσ_fderiv.comp_hasDerivAt (x 0) hd_slice).const_mul (cylRho x)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    rw [partialX0_def, Filter.EventuallyEq.deriv_eq hev_t, hd_q.deriv,
      ContinuousLinearMap.comp_apply, show σCLM (1, 0) = EuclideanSpace.single 0 1 by simp [σCLM],
      ← partialDeriv_def]
  have hprho : partialRho (meridRadialProfile V x) (x 0, cylRho x) = q x + κ * cylRho x ^ 2 := by
    have hev_r := (by fun_prop : ContinuousAt (fun r : ℝ ↦ (x 0, r)) (cylRho x)).eventually hprof_ev
    have hd_slice :=
      HasDerivAt.prodMk (hasDerivAt_const (cylRho x) (x 0)) (hasDerivAt_id' (cylRho x))
    have hprod : HasDerivAt (fun r ↦ r * q (σCLM (x 0, r)))
        (1 * q (σCLM (x 0, cylRho x)) + cylRho x * ((fderiv ℝ q x).comp σCLM) (0, 1)) (cylRho x) :=
      ((hasDerivAt_id' (cylRho x)).mul
        (hqσ_fderiv.comp_hasDerivAt (cylRho x) hd_slice)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    rw [partialRho_def, Filter.EventuallyEq.deriv_eq hev_r, hprod.deriv, hσ_at,
      ContinuousLinearMap.comp_apply, show σCLM (0, 1) = u_rad by simp [σCLM]]
    dsimp only [u_rad]; simp only [map_add, map_smul, smul_eq_mul, ← partialDeriv_def]
    rw [hq_m (by decide), hq_m (by decide), hq_m (by decide)]
    field_simp [hxρ.ne']; rw [← hsq]; ring
  have hp_V00 : partialDeriv (fun y ↦ V y 0) 0 x = -κ * cylRho x ^ 2 + (α - 3) * q x := by
    rw [divergence_def, Fin.sum_univ_four, hp_Vl (by decide) 1, hp_Vl (by decide) 2,
      hp_Vl (by decide) 3, hq_m (by decide), hq_m (by decide), hq_m (by decide),
      hV_eq_q x hxΛ 1 (by decide), hV_eq_q x hxΛ 2 (by decide),
      hV_eq_q x hxΛ 3 (by decide)] at hdiv_eq; simp only [↓reduceIte] at hdiv_eq
    have hlin : (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) *
        (partialDeriv (fun y ↦ V y 0) 0 x - (-κ * cylRho x ^ 2 + (α - 3) * q x)) = 0 := by
      linear_combination hdiv_eq + (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * κ * hsq
    linarith [(mul_eq_zero.mp hlin).resolve_left (show x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≠ 0 by
      rw [← hsq]; positivity)]
  ext l m; rw [jacobianMatrix_def, Matrix.of_apply, alphaMeridJacobian_def]; dsimp only
  rw [Matrix.of_apply]
  have hfin2 : ∀ h, (⟨2, h⟩ : Fin 4) = 2 := fun _ ↦ rfl
  have hfin3 : ∀ h, (⟨3, h⟩ : Fin 4) = 3 := fun _ ↦ rfl
  by_cases hl : l = 0 <;> by_cases hm : m = 0
  · subst hl; subst hm; rw [hp_V00, hprho, hprof_at]; field_simp [hxρ.ne']; ring
  · subst hl; rw [hcurl 0 m, hp_Vl hm 0, hpx0]
    fin_cases m <;> first | exact absurd rfl hm | (simp; field_simp [hxρ.ne'])
  · subst hm; rw [hp_Vl hl 0, hpx0]
    fin_cases l <;> first | exact absurd rfl hl | (simp; field_simp [hxρ.ne'])
  · rw [hp_Vl hl m, hq_m hm, hprho, hprof_at]
    by_cases hlm : l = m
    · subst hlm; rw [ite_eq_left rfl]
      fin_cases l <;> first
        | exact absurd rfl hl
        | (simp only [Fin.mk_one, hfin2, hfin3]; field_simp [hxρ.ne']; rw [hsq]; ring)
    · rw [ite_eq_right (Ne.symm hlm), add_zero]
      fin_cases l <;> fin_cases m <;> first
        | exact absurd rfl hl | exact absurd rfl hm | exact absurd rfl hlm
        | (simp only [Fin.mk_one, hfin2, hfin3]; field_simp [hxρ.ne']; ring)

/-- Degeneracy of any second-kind $\alpha$-meridional mapping coincides with zero determinant. -/
theorem isDegeneratePoint_secondKind_iff {α : ℝ}
    {V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} {Λ : Set (EuclideanSpace ℝ (Fin 4))}
    (hV : IsAlphaMeridMappingSecondKindOn α V Λ) {x : EuclideanSpace ℝ (Fin 4)} (hxΛ : x ∈ Λ) :
    IsDegeneratePoint V x ↔ (alphaMeridJacobian α (meridRadialProfile V x) x).det = 0 := by
  change (jacobianMatrix V x).det = 0 ↔ _
  rw [jacobianMatrix_eq_alphaMeridJacobian_of_secondKind hV hxΛ]

/-- For `V = meridionalVectorField V₀ Vρ` of the second kind on $\Lambda$, `degenerateSet V Λ`
coincides with `{x ∈ Λ | (alphaMeridJacobian α Vρ x).det = 0}`. -/
theorem degenerateSet_secondKind_meridionalVectorField {α : ℝ} {V₀ Vρ : ℝ × ℝ → ℝ}
    {Λ : Set (EuclideanSpace ℝ (Fin 4))}
    (hV : IsAlphaMeridMappingSecondKindOn α (meridionalVectorField V₀ Vρ) Λ)
    (hdiff₀ : ∀ x ∈ Λ, DifferentiableAt ℝ V₀ (x 0, cylRho x))
    (hdiffρ : ∀ x ∈ Λ, DifferentiableAt ℝ Vρ (x 0, cylRho x)) :
    degenerateSet (meridionalVectorField V₀ Vρ) Λ =
      {x ∈ Λ | (alphaMeridJacobian α Vρ x).det = 0} := by
  ext x
  change (x ∈ Λ ∧ (jacobianMatrix (meridionalVectorField V₀ Vρ) x).det = 0) ↔
    (x ∈ Λ ∧ (alphaMeridJacobian α Vρ x).det = 0)
  refine and_congr_right fun hx ↦ ?_
  obtain ⟨⟨hx1, _, _⟩, hCR, -⟩ := hV.2.2.2.2 x hx
  have hxρ : 0 < cylRho x := by rw [cylRho_def]; exact Real.sqrt_pos.mpr (by positivity)
  rw [(jacobianMatrix_meridionalVectorField_eq hxρ (hdiff₀ x hx) (hdiffρ x hx)
    ((isAlphaAxialFieldAt_meridionalVectorField_iff α hxρ (hdiff₀ x hx) (hdiffρ x hx)).mp
      ((isAlphaAxialCRAt_quatConjVec_iff α _ x).mp hCR))).1]

/-- Positive spatial octant $\{x \in \mathbb{R}^4 \mid x_1, x_2, x_3 > 0\}$: open, simply connected,
and away from coordinate hyperplanes. -/
theorem positiveOctant4D_open_simplyConnected :
    let Λ : Set (EuclideanSpace ℝ (Fin 4)) := {x | 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3}
    IsOpen Λ ∧ IsSimplyConnected Λ ∧ ∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0 ∧ x 3 ≠ 0 := by
  let Λ : Set (EuclideanSpace ℝ (Fin 4)) := {x | 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3}
  let P (i : Fin 4) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hopen : IsOpen Λ := (isOpen_lt continuous_const (P 1)).inter
    ((isOpen_lt continuous_const (P 2)).inter (isOpen_lt continuous_const (P 3)))
  have hconv : Convex ℝ Λ := fun x ⟨hx1, hx2, hx3⟩ y ⟨hy1, hy2, hy3⟩ a b ha hb hab ↦ by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; rw [zero_smul, zero_add, one_smul]; exact ⟨hy1, hy2, hy3⟩
    · exact ⟨add_pos_of_pos_of_nonneg (mul_pos ha_pos hx1) (mul_nonneg hb hy1.le),
        add_pos_of_pos_of_nonneg (mul_pos ha_pos hx2) (mul_nonneg hb hy2.le),
        add_pos_of_pos_of_nonneg (mul_pos ha_pos hx3) (mul_nonneg hb hy3.le)⟩
  have _ : ContractibleSpace Λ := hconv.contractibleSpace ⟨WithLp.toLp 2 ![0, 1, 1, 1], by simp [Λ]⟩
  exact ⟨hopen, SimplyConnectedSpace.ofContractible Λ,
    fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1.ne', h2.ne', h3.ne'⟩⟩

private lemma contDiffOn_meridionalVectorField {V₀ Vρ : ℝ × ℝ → ℝ}
    {Λ : Set (EuclideanSpace ℝ (Fin 4))} (hρ : ∀ x ∈ Λ, 0 < cylRho x)
    (hV₀ : ∀ x ∈ Λ, ContDiffAt ℝ 1 V₀ (x 0, cylRho x))
    (hVρ : ∀ x ∈ Λ, ContDiffAt ℝ 1 Vρ (x 0, cylRho x)) :
    ContDiffOn ℝ 1 (meridionalVectorField V₀ Vρ) Λ := fun x hxΛ ↦ by
  have hx := hρ x hxΛ
  have hmap := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt.prodMk
    ((contDiffAt_cylRho hx).of_le (m := 1) le_top)
  have hinv := ((contDiffAt_cylRho hx).of_le (m := 1) le_top).inv hx.ne'
  have hcm : ∀ m : Fin 4,
      ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin 4) ↦ meridionalVectorField V₀ Vρ y m) x := by
    intro m; by_cases hm : m = 0
    · subst hm; exact (hV₀ x hxΛ).comp x hmap
    · rw [show (fun y ↦ meridionalVectorField V₀ Vρ y m) =
        fun y ↦ Vρ (y 0, cylRho y) * (y m * (cylRho y)⁻¹) from
        funext fun y ↦ by rw [meridionalVectorField_pos V₀ Vρ y hm, div_eq_mul_inv]]
      exact ((hVρ x hxΛ).comp x hmap).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) m).contDiff.contDiffAt.mul hinv)
  exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 ↦ ℝ).symm.contDiff.contDiffAt.comp x
    (contDiffAt_pi.mpr hcm)).contDiffWithinAt

/-- Non-vacuity instantiation of `IsAlphaMeridMappingFirstKindOn` on the positive spatial octant. -/
theorem isAlphaMeridMappingFirstKindOn_radial_posOctant {α : ℝ} (hα : α ≠ 0) :
    let Vρ : ℝ × ℝ → ℝ := fun q ↦ q.2 ^ (α - 2); let V := meridionalVectorField (fun _ ↦ 0) Vρ
    IsAlphaMeridMappingFirstKindOn α (fun y ↦ quatConjVec (V y))
      {x | 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3} := by
  let Vρ : ℝ × ℝ → ℝ := fun q ↦ q.2 ^ (α - 2); let V := meridionalVectorField (fun _ ↦ 0) Vρ
  obtain ⟨hopen, hsc, hne0⟩ := positiveOctant4D_open_simplyConnected
  have hV_c1 := contDiffOn_meridionalVectorField (V₀ := fun _ ↦ 0) (Vρ := Vρ)
    (Λ := {x | 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3}) (fun x hx ↦ cylRho_pos_of_three_pos hx.2.2)
    (fun _ _ ↦ contDiffAt_const) fun x hx ↦
      (Real.contDiffAt_rpow_const_of_ne (cylRho_pos_of_three_pos hx.2.2).ne').comp
        (x 0, cylRho x) contDiffAt_snd
  refine ⟨hopen, hsc, hα, (contDiff_quatConjVec.of_le le_top).comp_contDiffOn hV_c1,
    fun x hx ↦ ⟨hne0 x hx, ?_,
      isAxialSymmAt_iff_quatConjVec.mpr (isAxialSymmAt_meridionalVectorField _ _ x)⟩⟩
  have hρ : 0 < cylRho x := cylRho_pos_of_three_pos hx.2.2
  have hdρ : DifferentiableAt ℝ Vρ (x 0, cylRho x) :=
    ((Real.contDiffAt_rpow_const_of_ne hρ.ne').comp (x 0, cylRho x)
      contDiffAt_snd).differentiableAt one_ne_zero
  rw [isAlphaAxialCRAt_quatConjVec_iff,
    isAlphaAxialFieldAt_meridionalVectorField_iff α hρ (differentiableAt_const 0) hdρ,
    isAlphaMeridFieldSysAt_def]
  have hrho_ρ : partialRho Vρ (x 0, cylRho x) = (α - 2) * (cylRho x) ^ (α - 2 - 1) :=
    partialRho_of_hasDerivAt (by
      simpa using Real.hasDerivAt_rpow_const (x := cylRho x) (p := α - 2) (Or.inl hρ.ne'))
  have hpow : cylRho x * (cylRho x) ^ (α - 2 - 1) = (cylRho x) ^ (α - 2) := by
    nth_rw 1 [← Real.rpow_one (cylRho x)]; rw [← Real.rpow_add hρ]; congr 1; ring
  rw [show partialX0 (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (x 0, cylRho x) = 0 by simp [partialX0_def],
    show partialRho (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (x 0, cylRho x) = 0 by simp [partialRho_def],
    show partialX0 Vρ (x 0, cylRho x) = 0 by dsimp [Vρ]; simp [partialX0_def], hrho_ρ]
  dsimp [Vρ]; exact ⟨by linear_combination (α - 2) * hpow, rfl⟩

/-- Non-vacuity instantiation of `IsAlphaMeridMappingSecondKindOn` on the positive octant. -/
theorem isAlphaMeridMappingSecondKindOn_radial_posOctant {α : ℝ} (hα : α ≠ 0) :
    IsAlphaMeridMappingSecondKindOn α (meridionalVectorField (fun _ ↦ 0) (fun q ↦ q.2 ^ (α - 2)))
      {x | 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3} := isAlphaMeridMappingFirstKindOn_radial_posOctant hα

/-! ### 4. Modified harmonic specialization ($\alpha = -2$) and Bessel $J_{-3/2}$ example -/

/-- Specialization of `\label{A_4^alpha system-meridional}` to $\alpha = -2$. -/
theorem isAlphaVekuaMeridAt_neg_two_iff (u₀ uρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    IsAlphaVekuaMeridAt (-2) u₀ uρ p ↔ p.2 * (partialX0 u₀ p - partialRho uρ p) - 4 * uρ p = 0 ∧
      partialRho u₀ p = -partialX0 uρ p := by
  rw [isAlphaVekuaMeridAt_def]; exact and_congr_left' ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Specialization of `\label{Bryukhov-merid-4}` to $\alpha = -2$. -/
theorem isAlphaMeridFieldSysAt_neg_two_iff (V₀ Vρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    IsAlphaMeridFieldSysAt (-2) V₀ Vρ p ↔ p.2 * (partialX0 V₀ p + partialRho Vρ p) + 4 * Vρ p = 0 ∧
      partialRho V₀ p = partialX0 Vρ p := by
  rw [isAlphaMeridFieldSysAt_def]; exact and_congr_left' ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Specialization of GASPE to $\alpha = -2$. -/
theorem isGASPEAt_neg_two_iff (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : IsGASPEAt (-2) g p ↔
    p.2 * (partialX0 (partialX0 g) p + partialRho (partialRho g) p) + 4 * partialRho g p = 0 := by
  rw [isGASPEAt_def]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Specialization of conjugate GASPE to $\alpha = -2$. -/
theorem isConjugateGASPEAt_neg_two_iff (gHat : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    IsConjugateGASPEAt (-2) gHat p ↔
      p.2 * (partialX0 (partialX0 gHat) p + partialRho (partialRho gHat) p) -
        4 * partialRho gHat p = 0 := by
  rw [isConjugateGASPEAt_def]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Explicit $4 \times 4$ modified-harmonic ($\alpha = -2$) meridional Jacobian matrix. -/
noncomputable def modifHarmMeridJacobian (Vρ : ℝ × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  let ρ := cylRho x; let p := (x 0, ρ)
  let dV₀ := partialX0 Vρ p; let dVρ := partialRho Vρ p; let q := Vρ p / ρ
  Matrix.of fun l m ↦ match l, m with
    | 0, 0 => -dVρ - 4 * q | 0, 1 | 1, 0 => dV₀ * (x 1 / ρ)
    | 0, 2 | 2, 0 => dV₀ * (x 2 / ρ) | 0, 3 | 3, 0 => dV₀ * (x 3 / ρ)
    | 1, 1 => dVρ * (x 1 ^ 2 / ρ ^ 2) + q * ((x 2 ^ 2 + x 3 ^ 2) / ρ ^ 2)
    | 2, 2 => dVρ * (x 2 ^ 2 / ρ ^ 2) + q * ((x 1 ^ 2 + x 3 ^ 2) / ρ ^ 2)
    | 3, 3 => dVρ * (x 3 ^ 2 / ρ ^ 2) + q * ((x 1 ^ 2 + x 2 ^ 2) / ρ ^ 2)
    | 1, 2 | 2, 1 => (dVρ - q) * (x 1 * x 2 / ρ ^ 2)
    | 1, 3 | 3, 1 => (dVρ - q) * (x 1 * x 3 / ρ ^ 2)
    | 2, 3 | 3, 2 => (dVρ - q) * (x 2 * x 3 / ρ ^ 2)

/-- Definitional unfolding of `modifHarmMeridJacobian`. -/
theorem modifHarmMeridJacobian_def (Vρ : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    modifHarmMeridJacobian Vρ x =
      let ρ := cylRho x; let p := (x 0, ρ)
      let dV₀ := partialX0 Vρ p; let dVρ := partialRho Vρ p; let q := Vρ p / ρ
      Matrix.of fun l m ↦ match l, m with
        | 0, 0 => -dVρ - 4 * q | 0, 1 | 1, 0 => dV₀ * (x 1 / ρ)
        | 0, 2 | 2, 0 => dV₀ * (x 2 / ρ) | 0, 3 | 3, 0 => dV₀ * (x 3 / ρ)
        | 1, 1 => dVρ * (x 1 ^ 2 / ρ ^ 2) + q * ((x 2 ^ 2 + x 3 ^ 2) / ρ ^ 2)
        | 2, 2 => dVρ * (x 2 ^ 2 / ρ ^ 2) + q * ((x 1 ^ 2 + x 3 ^ 2) / ρ ^ 2)
        | 3, 3 => dVρ * (x 3 ^ 2 / ρ ^ 2) + q * ((x 1 ^ 2 + x 2 ^ 2) / ρ ^ 2)
        | 1, 2 | 2, 1 => (dVρ - q) * (x 1 * x 2 / ρ ^ 2)
        | 1, 3 | 3, 1 => (dVρ - q) * (x 1 * x 3 / ρ ^ 2)
        | 2, 3 | 3, 2 => (dVρ - q) * (x 2 * x 3 / ρ ^ 2) := rfl

/-- At $\alpha = -2$, `alphaMeridJacobian (-2) Vρ x` equals `modifHarmMeridJacobian Vρ x`. -/
theorem alphaMeridJacobian_neg_two_eq (Vρ : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    alphaMeridJacobian (-2) Vρ x = modifHarmMeridJacobian Vρ x := by
  ext l m; rw [alphaMeridJacobian_def, modifHarmMeridJacobian_def]
  fin_cases l <;> fin_cases m <;> simp only [Matrix.of_apply, Fin.isValue]; ring

/-- Eigenvalue characterization `\label{modif-harm-merid-lambda-4}` for
`modifHarmMeridJacobian Vρ x` when `0 < cylRho x`. -/
theorem isRoot_charpoly_modifHarmMeridJacobian_iff (Vρ : ℝ × ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) (μ : ℝ) :
    let p := (x 0, cylRho x); let q := Vρ p / cylRho x
    let S := Real.sqrt ((2 * q + partialRho Vρ p) ^ 2 + partialX0 Vρ p ^ 2)
    (modifHarmMeridJacobian Vρ x).charpoly.IsRoot μ ↔
      μ = q ∨ μ = -2 * q + S ∨ μ = -2 * q - S := by
  dsimp only; have hs := isRoot_charpoly_alphaMeridJacobian_simplified_iff (-2) Vρ hx μ
  dsimp only at hs; rw [← alphaMeridJacobian_neg_two_eq, hs, show ((-2 : ℝ) - 2) / 2 = -2 by
    norm_num, show (-2 * (Vρ (x 0, cylRho x) / cylRho x) - partialRho Vρ (x 0, cylRho x)) ^ 2 =
    (2 * (Vρ (x 0, cylRho x) / cylRho x) + partialRho Vρ (x 0, cylRho x)) ^ 2 by ring]

/-- Degenerate-point criterion for `modifHarmMeridJacobian Vρ x` when `0 < cylRho x`. -/
theorem det_modifHarmMeridJacobian_eq_zero_iff (Vρ : ℝ × ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    (modifHarmMeridJacobian Vρ x).det = 0 ↔ Vρ (x 0, cylRho x) = 0 ∨
      partialX0 Vρ (x 0, cylRho x) ^ 2 + partialRho Vρ (x 0, cylRho x) ^ 2 +
        4 * (Vρ (x 0, cylRho x) / cylRho x) * partialRho Vρ (x 0, cylRho x) = 0 := by
  rw [← alphaMeridJacobian_neg_two_eq, det_alphaMeridJacobian_eq_zero_iff (-2) Vρ hx]
  exact or_congr_right ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Degenerate-point criterion for a $2$-modified harmonic meridional field
`V = meridionalVectorField V₀ Vρ` satisfying $V_\rho / \rho = V_m / x_m$. -/
theorem isDegeneratePoint_modifHarmMeridField_iff {V₀ Vρ : ℝ × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (hV₀ : DifferentiableAt ℝ V₀ (x 0, cylRho x)) (hVρ : DifferentiableAt ℝ Vρ (x 0, cylRho x))
    (hsys : IsAlphaMeridFieldSysAt (-2) V₀ Vρ (x 0, cylRho x)) :
    (∀ m : Fin 4, m ≠ 0 → x m ≠ 0 →
      meridionalVectorField V₀ Vρ x m / x m = Vρ (x 0, cylRho x) / cylRho x) ∧
    (IsDegeneratePoint (meridionalVectorField V₀ Vρ) x ↔ Vρ (x 0, cylRho x) = 0 ∨
      partialX0 Vρ (x 0, cylRho x) ^ 2 + partialRho Vρ (x 0, cylRho x) ^ 2 +
        4 * (Vρ (x 0, cylRho x) / cylRho x) * partialRho Vρ (x 0, cylRho x) = 0) := by
  refine ⟨fun m hm hxm ↦ by rw [meridionalVectorField_pos V₀ Vρ x hm]; field_simp [hx.ne', hxm], ?_⟩
  change (jacobianMatrix (meridionalVectorField V₀ Vρ) x).det = 0 ↔ _
  rw [(jacobianMatrix_meridionalVectorField_eq hx hV₀ hVρ hsys).1, alphaMeridJacobian_neg_two_eq]
  exact det_modifHarmMeridJacobian_eq_zero_iff Vρ hx

/-- Bessel $J_{-3/2}$ generalized axially symmetric potential for $\alpha = -2$. -/
noncomputable def besselModifHarmPotential (β : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (β * p.1) * p.2 ^ (-3 / 2 : ℝ) * Real.besselJ (-3 / 2) (β * p.2)

/-- Definitional unfolding of `besselModifHarmPotential`. -/
theorem besselModifHarmPotential_def (β : ℝ) (p : ℝ × ℝ) : besselModifHarmPotential β p =
    Real.exp (β * p.1) * p.2 ^ (-3 / 2 : ℝ) * Real.besselJ (-3 / 2) (β * p.2) := rfl

/-- Longitudinal component $V_0 = \partial_{x_0} g$ of the Bessel $2$-modified harmonic field. -/
noncomputable def besselModifHarmV0 (β : ℝ) (p : ℝ × ℝ) : ℝ :=
  β * Real.exp (β * p.1) * p.2 ^ (-3 / 2 : ℝ) * Real.besselJ (-3 / 2) (β * p.2)

/-- Definitional unfolding of `besselModifHarmV0`. -/
theorem besselModifHarmV0_def (β : ℝ) (p : ℝ × ℝ) : besselModifHarmV0 β p =
    β * Real.exp (β * p.1) * p.2 ^ (-3 / 2 : ℝ) * Real.besselJ (-3 / 2) (β * p.2) := rfl

/-- Radial component $V_\rho = \partial_\rho g$ of the Bessel $2$-modified harmonic field. -/
noncomputable def besselModifHarmVRho (β : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (β * p.1) * p.2 ^ (-3 / 2 : ℝ) *
    (β * deriv (Real.besselJ (-3 / 2)) (β * p.2) - 3 / (2 * p.2) * Real.besselJ (-3 / 2) (β * p.2))

/-- Definitional unfolding of `besselModifHarmVRho`. -/
theorem besselModifHarmVRho_def (β : ℝ) (p : ℝ × ℝ) :
    besselModifHarmVRho β p = Real.exp (β * p.1) * p.2 ^ (-3 / 2 : ℝ) *
      (β * deriv (Real.besselJ (-3 / 2)) (β * p.2) -
        3 / (2 * p.2) * Real.besselJ (-3 / 2) (β * p.2)) := rfl

private lemma besselModifHarmPotential_eq_separated (β : ℝ) :
    besselModifHarmPotential β = fun q : ℝ × ℝ ↦
      (1 * Real.cosh (β * q.1) + 1 * Real.sinh (β * q.1)) * (q.2 ^ (((-2 : ℝ) - 1) / 2) *
        (1 * Real.besselJ (((-2 : ℝ) - 1) / 2) (β * q.2) +
          0 * (Complex.besselY ((((-2 : ℝ) - 1) / 2 : ℝ) : ℂ) ((β * q.2 : ℝ) : ℂ)).re)) := by
  ext q; rw [besselModifHarmPotential_def, show ((-2 : ℝ) - 1) / 2 = -3 / 2 by norm_num,
    one_mul, one_mul, one_mul, zero_mul, add_zero, Real.cosh_add_sinh, mul_assoc]

/-- `besselModifHarmPotential β` is $C^2$ at `(x₀, ρ)` whenever `0 < β` and `0 < ρ`. -/
theorem contDiffAt_besselModifHarmPotential {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (x₀ : ℝ) :
    ContDiffAt ℝ 2 (besselModifHarmPotential β) (x₀, ρ) := by
  rw [besselModifHarmPotential_eq_separated]
  exact contDiffAt_separated_bessel hρ hβ (-2) 1 0 1 1 x₀

/-- `besselModifHarmPotential β` satisfies GASPE for $\alpha = -2$ whenever `0 < β` and `0 < ρ`. -/
theorem isGASPEAt_besselModifHarmPotential {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (x₀ : ℝ) :
    IsGASPEAt (-2) (besselModifHarmPotential β) (x₀, ρ) := by
  rw [besselModifHarmPotential_eq_separated]; exact isGASPEAt_separated_bessel hρ hβ (-2) 1 0 1 1 x₀

/-- Longitudinal partial derivative $\partial_{x_0} g = V_0$ for `besselModifHarmPotential`. -/
theorem partialX0_besselModifHarmPotential (β x₀ ρ : ℝ) :
    partialX0 (besselModifHarmPotential β) (x₀, ρ) = besselModifHarmV0 β (x₀, ρ) := by
  refine partialX0_of_hasDerivAt ?_
  have hexp := (Real.hasDerivAt_exp (β * x₀)).comp x₀
    (by simpa [one_mul] using (hasDerivAt_id x₀).const_mul β)
  exact ((hexp.mul_const (ρ ^ (-3 / 2 : ℝ))).mul_const
    (Real.besselJ (-3 / 2) (β * ρ))).congr_deriv (by rw [besselModifHarmV0_def]; ring)

/-- Radial partial derivative $\partial_\rho g = V_\rho$ for `besselModifHarmPotential`. -/
theorem partialRho_besselModifHarmPotential {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (x₀ : ℝ) :
    partialRho (besselModifHarmPotential β) (x₀, ρ) = besselModifHarmVRho β (x₀, ρ) := by
  refine partialRho_of_hasDerivAt ?_
  have hpow : HasDerivAt (fun r : ℝ ↦ r ^ (-3 / 2 : ℝ)) ((-3 / 2 : ℝ) * ρ ^ (-3 / 2 - 1 : ℝ)) ρ :=
    by simpa using Real.hasDerivAt_rpow_const (x := ρ) (p := -3 / 2) (Or.inl hρ.ne')
  have hJ := (Real.hasDerivAt_besselJ_div (-3 / 2) (mul_pos hβ hρ)).differentiableAt.hasDerivAt.comp
    ρ (by simpa [one_mul] using (hasDerivAt_id ρ).const_mul β)
  have hev : (fun r ↦ besselModifHarmPotential β (x₀, r)) =ᶠ[𝓝 ρ]
      fun r ↦ Real.exp (β * x₀) * (r ^ (-3 / 2 : ℝ) * Real.besselJ (-3 / 2) (β * r)) :=
    Eventually.of_forall fun r ↦ by dsimp only; rw [besselModifHarmPotential_def]; ring
  refine (((hpow.mul hJ).const_mul (Real.exp (β * x₀))).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [besselModifHarmVRho_def, Real.rpow_sub_one hρ.ne']; dsimp only [Function.comp_apply]
  field_simp [hρ.ne']; ring

/-- Longitudinal partial derivative $\partial_{x_0} V_\rho = \breve{\beta} V_\rho$. -/
theorem partialX0_besselModifHarmVRho (β x₀ ρ : ℝ) :
    partialX0 (besselModifHarmVRho β) (x₀, ρ) = β * Real.exp (β * x₀) * ρ ^ (-3 / 2 : ℝ) *
      (β * deriv (Real.besselJ (-3 / 2)) (β * ρ) -
        3 / (2 * ρ) * Real.besselJ (-3 / 2) (β * ρ)) := by
  refine partialX0_of_hasDerivAt ?_
  have hexp := (Real.hasDerivAt_exp (β * x₀)).comp x₀
    (by simpa [one_mul] using (hasDerivAt_id x₀).const_mul β)
  exact ((hexp.mul_const (ρ ^ (-3 / 2 : ℝ))).mul_const
    (β * deriv (Real.besselJ (-3 / 2)) (β * ρ) -
      3 / (2 * ρ) * Real.besselJ (-3 / 2) (β * ρ))).congr_deriv (by ring)

/-- Radial partial derivative $\partial_\rho V_\rho$ for `besselModifHarmVRho`. -/
theorem partialRho_besselModifHarmVRho {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (x₀ : ℝ) :
    partialRho (besselModifHarmVRho β) (x₀, ρ) = Real.exp (β * x₀) * ρ ^ (-3 / 2 : ℝ) *
      (β ^ 2 * deriv (deriv (Real.besselJ (-3 / 2))) (β * ρ) -
        3 * β / ρ * deriv (Real.besselJ (-3 / 2)) (β * ρ) +
        15 / (4 * ρ ^ 2) * Real.besselJ (-3 / 2) (β * ρ)) := by
  refine partialRho_of_hasDerivAt ?_
  have hx : 0 < β * ρ := mul_pos hβ hρ
  have hlin : HasDerivAt (fun r : ℝ ↦ β * r) β ρ := by
    simpa [one_mul] using (hasDerivAt_id ρ).const_mul β
  have hpow : HasDerivAt (fun r : ℝ ↦ r ^ (-3 / 2 : ℝ)) ((-3 / 2 : ℝ) * ρ ^ (-3 / 2 - 1 : ℝ)) ρ :=
    by simpa using Real.hasDerivAt_rpow_const (x := ρ) (p := -3 / 2) (Or.inl hρ.ne')
  have hJ := (Real.hasDerivAt_besselJ_div (-3 / 2) hx).differentiableAt.hasDerivAt.comp ρ hlin
  have hdJ_diff : DifferentiableAt ℝ (deriv (Real.besselJ (-3 / 2))) (β * ρ) := by
    have hev : deriv (Real.besselJ (-3 / 2)) =ᶠ[𝓝 (β * ρ)]
        fun t ↦ (Real.besselJ (-3 / 2 - 1) t - Real.besselJ (-3 / 2 + 1) t) / 2 := by
      filter_upwards [eventually_gt_nhds hx] with t ht using
        Real.deriv_besselJ_eq_sub_div (-3 / 2) ht
    exact ((((Real.hasDerivAt_besselJ_div (-3 / 2 - 1) hx).sub
      (Real.hasDerivAt_besselJ_div (-3 / 2 + 1) hx)).div_const 2).congr_of_eventuallyEq
      hev).differentiableAt
  have hdJ := (hdJ_diff.hasDerivAt.comp ρ hlin).const_mul β
  have hinv := (hasDerivAt_inv hρ.ne').const_mul (3 / 2 : ℝ)
  have hev : (fun r ↦ besselModifHarmVRho β (x₀, r)) =ᶠ[𝓝 ρ] fun r ↦ Real.exp (β * x₀) *
      (r ^ (-3 / 2 : ℝ) * (β * deriv (Real.besselJ (-3 / 2)) (β * r) -
        (3 / 2 : ℝ) * r⁻¹ * Real.besselJ (-3 / 2) (β * r))) :=
    Eventually.of_forall fun r ↦ by dsimp only; rw [besselModifHarmVRho_def]; dsimp only; ring
  refine (((hpow.mul (hdJ.sub (hinv.mul hJ))).const_mul (Real.exp (β * x₀))).congr_of_eventuallyEq
    hev).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, Real.rpow_sub_one hρ.ne']
  field_simp [hρ.ne']; ring

private lemma contDiffAt_besselModifHarmV0_VRho {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (x₀ : ℝ) :
    ContDiffAt ℝ 1 (besselModifHarmV0 β) (x₀, ρ) ∧
      ContDiffAt ℝ 1 (besselModifHarmVRho β) (x₀, ρ) := by
  have hg := contDiffAt_besselModifHarmPotential hβ hρ x₀
  refine ⟨(contDiffAt_partialX0 hg).congr_of_eventuallyEq
    (Eventually.of_forall fun q ↦ (partialX0_besselModifHarmPotential β q.1 q.2).symm),
    (contDiffAt_partialRho hg).congr_of_eventuallyEq ?_⟩
  filter_upwards [(continuous_snd.tendsto (x₀, ρ)).eventually (eventually_gt_nhds hρ)] with q hq
  exact (partialRho_besselModifHarmPotential hβ hq q.1).symm

/-- `(besselModifHarmV0 β, besselModifHarmVRho β)` satisfies `\label{Bryukhov-merid-4}` for
$\alpha = -2$ whenever `0 < β` and `0 < ρ`. -/
theorem isAlphaMeridFieldSysAt_besselModifHarm {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (x₀ : ℝ) :
    IsAlphaMeridFieldSysAt (-2) (besselModifHarmV0 β) (besselModifHarmVRho β) (x₀, ρ) := by
  have hsys := (isGASPEAt_iff_meridFieldSys (-2) (contDiffAt_besselModifHarmPotential hβ hρ x₀)).mp
    (isGASPEAt_besselModifHarmPotential hβ hρ x₀)
  have hd1 : partialX0 (besselModifHarmV0 β) (x₀, ρ) =
      partialX0 (partialX0 (besselModifHarmPotential β)) (x₀, ρ) :=
    Filter.EventuallyEq.deriv_eq
      (Eventually.of_forall fun t ↦ (partialX0_besselModifHarmPotential β t ρ).symm)
  have hd2 : partialRho (besselModifHarmVRho β) (x₀, ρ) =
      partialRho (partialRho (besselModifHarmPotential β)) (x₀, ρ) :=
    Filter.EventuallyEq.deriv_eq ((eventually_gt_nhds hρ).mono fun r hr ↦
      (partialRho_besselModifHarmPotential hβ hr x₀).symm)
  have hd3 : partialRho (besselModifHarmV0 β) (x₀, ρ) =
      partialRho (partialX0 (besselModifHarmPotential β)) (x₀, ρ) :=
    Filter.EventuallyEq.deriv_eq
      (Eventually.of_forall fun r ↦ (partialX0_besselModifHarmPotential β x₀ r).symm)
  have hd4 : partialX0 (besselModifHarmVRho β) (x₀, ρ) =
      partialX0 (partialRho (besselModifHarmPotential β)) (x₀, ρ) :=
    Filter.EventuallyEq.deriv_eq
      (Eventually.of_forall fun t ↦ (partialRho_besselModifHarmPotential hβ hρ t).symm)
  rw [isAlphaMeridFieldSysAt_def] at hsys ⊢
  rw [hd1, hd2, hd3, hd4, ← partialRho_besselModifHarmPotential hβ hρ x₀]; exact hsys

/-- The lifted Bessel meridional field satisfies `IsAlphaAxialFieldAt (-2)`. -/
theorem isAlphaAxialFieldAt_besselModifHarm {β : ℝ} (hβ : 0 < β)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    IsAlphaAxialFieldAt (-2)
      (meridionalVectorField (besselModifHarmV0 β) (besselModifHarmVRho β)) x := by
  obtain ⟨hc0, hcρ⟩ := contDiffAt_besselModifHarmV0_VRho hβ hx (x 0)
  exact (isAlphaAxialFieldAt_meridionalVectorField_iff (-2) hx
    (hc0.differentiableAt one_ne_zero) (hcρ.differentiableAt one_ne_zero)).mpr
    (isAlphaMeridFieldSysAt_besselModifHarm hβ hx (x 0))

private lemma rpow_neg_three_halves_eq {ρ : ℝ} (hρ : 0 < ρ) :
    ρ ^ (-3 / 2 : ℝ) = (ρ * Real.sqrt ρ)⁻¹ ∧ ρ ^ (-3 / 2 : ℝ) / ρ = (ρ ^ 2 * Real.sqrt ρ)⁻¹ := by
  have h1 : ρ * Real.sqrt ρ = ρ ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]; nth_rw 1 [← Real.rpow_one ρ]; rw [← Real.rpow_add hρ]; congr 1; norm_num
  have h2 : ρ ^ 2 * Real.sqrt ρ = ρ ^ (5 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_add hρ]; congr 1; norm_num
  refine ⟨by rw [h1, ← Real.rpow_neg hρ.le]; congr 1; norm_num, ?_⟩
  rw [h2, ← Real.rpow_neg hρ.le, div_eq_mul_inv, ← Real.rpow_neg_one ρ, ← Real.rpow_add hρ]
  congr 1; norm_num

/-- Exact characteristic-root formulas for the Bessel $2$-modified harmonic meridional field. -/
theorem isRoot_charpoly_besselModifHarm_iff {β : ℝ} (hβ : 0 < β)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) (μ : ℝ) :
    let ρ := cylRho x; let J := Real.besselJ (-3 / 2) (β * ρ)
    let J' := deriv (Real.besselJ (-3 / 2)) (β * ρ)
    let J'' := deriv (deriv (Real.besselJ (-3 / 2))) (β * ρ)
    let A := β * J' - 3 / (2 * ρ) * J; let B := β ^ 2 * J'' - β / ρ * J' + 3 / (4 * ρ ^ 2) * J
    let rad := (Real.exp (β * x 0) / (ρ * Real.sqrt ρ)) * Real.sqrt (β ^ 2 * A ^ 2 + B ^ 2)
    (jacobianMatrix (meridionalVectorField (besselModifHarmV0 β) (besselModifHarmVRho β))
      x).charpoly.IsRoot μ ↔ μ = (Real.exp (β * x 0) / (ρ ^ 2 * Real.sqrt ρ)) * A ∨
      μ = -2 * (Real.exp (β * x 0) / (ρ ^ 2 * Real.sqrt ρ)) * A + rad ∨
      μ = -2 * (Real.exp (β * x 0) / (ρ ^ 2 * Real.sqrt ρ)) * A - rad := by
  dsimp only; obtain ⟨hc0, hcρ⟩ := contDiffAt_besselModifHarmV0_VRho hβ hx (x 0)
  have hm := isRoot_charpoly_modifHarmMeridJacobian_iff (besselModifHarmVRho β) hx μ
  dsimp only at hm
  rw [(jacobianMatrix_meridionalVectorField_eq hx (hc0.differentiableAt one_ne_zero)
    (hcρ.differentiableAt one_ne_zero) (isAlphaMeridFieldSysAt_besselModifHarm hβ hx (x 0))).1,
    alphaMeridJacobian_neg_two_eq, hm]
  set ρ := cylRho x
  set A := β * deriv (Real.besselJ (-3 / 2)) (β * ρ) - 3 / (2 * ρ) * Real.besselJ (-3 / 2) (β * ρ)
  obtain ⟨hr1, hr2⟩ := rpow_neg_three_halves_eq hx
  have hq : besselModifHarmVRho β (x 0, ρ) / ρ =
      (Real.exp (β * x 0) / (ρ ^ 2 * Real.sqrt ρ)) * A := by
    rw [besselModifHarmVRho_def]; dsimp only
    rw [show Real.exp (β * x 0) * ρ ^ (-3 / 2 : ℝ) * A / ρ =
      Real.exp (β * x 0) * (ρ ^ (-3 / 2 : ℝ) / ρ) * A by ring, hr2]; ring
  have hS : Real.sqrt ((2 * (besselModifHarmVRho β (x 0, ρ) / ρ) +
        partialRho (besselModifHarmVRho β) (x 0, ρ)) ^ 2 +
        partialX0 (besselModifHarmVRho β) (x 0, ρ) ^ 2) =
      (Real.exp (β * x 0) / (ρ * Real.sqrt ρ)) *
        Real.sqrt (β ^ 2 * A ^ 2 + (β ^ 2 * deriv (deriv (Real.besselJ (-3 / 2))) (β * ρ) -
          β / ρ * deriv (Real.besselJ (-3 / 2)) (β * ρ) +
          3 / (4 * ρ ^ 2) * Real.besselJ (-3 / 2) (β * ρ)) ^ 2) := by
    rw [hq, partialRho_besselModifHarmVRho hβ hx (x 0), partialX0_besselModifHarmVRho, hr1,
      ← Real.sqrt_sq (by positivity : 0 ≤ Real.exp (β * x 0) / (ρ * Real.sqrt ρ)),
      ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; dsimp only [A]; field_simp [hx.ne', (Real.sqrt_pos.mpr hx).ne']; ring
  rw [hS, hq, show -2 * (Real.exp (β * x 0) / (ρ ^ 2 * Real.sqrt ρ) * A) =
    -2 * (Real.exp (β * x 0) / (ρ ^ 2 * Real.sqrt ρ)) * A by ring]

/-- Degenerate-point equations for the Bessel $2$-modified harmonic meridional field. -/
theorem isDegeneratePoint_besselModifHarm_iff {β : ℝ} (hβ : 0 < β)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    let ρ := cylRho x; let J := Real.besselJ (-3 / 2) (β * ρ)
    let J' := deriv (Real.besselJ (-3 / 2)) (β * ρ)
    let J'' := deriv (deriv (Real.besselJ (-3 / 2))) (β * ρ)
    IsDegeneratePoint (meridionalVectorField (besselModifHarmV0 β) (besselModifHarmVRho β)) x ↔
      β * J' - 3 / (2 * ρ) * J = 0 ∨ (β ^ 2 - 4 / ρ ^ 2) * (β * J' - 3 / (2 * ρ) * J) ^ 2 +
        (β ^ 2 * J'' - β / ρ * J' + 3 / (4 * ρ ^ 2) * J) ^ 2 = 0 := by
  dsimp only; obtain ⟨hc0, hcρ⟩ := contDiffAt_besselModifHarmV0_VRho hβ hx (x 0)
  rw [(isDegeneratePoint_modifHarmMeridField_iff hx (hc0.differentiableAt one_ne_zero)
    (hcρ.differentiableAt one_ne_zero) (isAlphaMeridFieldSysAt_besselModifHarm hβ hx (x 0))).2]
  set ρ := cylRho x; set A := β * deriv (Real.besselJ (-3 / 2)) (β * ρ) -
    3 / (2 * ρ) * Real.besselJ (-3 / 2) (β * ρ)
  have hpref : 0 < Real.exp (β * x 0) * ρ ^ (-3 / 2 : ℝ) :=
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx _)
  have h1 : besselModifHarmVRho β (x 0, ρ) = 0 ↔ A = 0 := by
    rw [besselModifHarmVRho_def, mul_eq_zero, or_iff_right hpref.ne']
  have h2 : partialX0 (besselModifHarmVRho β) (x 0, ρ) ^ 2 +
        partialRho (besselModifHarmVRho β) (x 0, ρ) ^ 2 +
        4 * (besselModifHarmVRho β (x 0, ρ) / ρ) * partialRho (besselModifHarmVRho β) (x 0, ρ) =
      (Real.exp (β * x 0) * ρ ^ (-3 / 2 : ℝ)) ^ 2 * ((β ^ 2 - 4 / ρ ^ 2) * A ^ 2 +
        (β ^ 2 * deriv (deriv (Real.besselJ (-3 / 2))) (β * ρ) -
          β / ρ * deriv (Real.besselJ (-3 / 2)) (β * ρ) +
          3 / (4 * ρ ^ 2) * Real.besselJ (-3 / 2) (β * ρ)) ^ 2) := by
    rw [partialX0_besselModifHarmVRho, partialRho_besselModifHarmVRho hβ hx (x 0),
      besselModifHarmVRho_def]; dsimp only [A]; field_simp [hx.ne']; ring
  rw [h1, h2, mul_eq_zero, or_iff_right (pow_ne_zero 2 hpref.ne')]

/-- At $\breve{\beta} = 1$, the Bessel $2$-modified harmonic expressions agree literally with the
unscaled formulas displayed in the Section 3 example. -/
theorem besselModifHarm_unit_beta_formulas {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (μ : ℝ) :
    let ρ := cylRho x; let J := Real.besselJ (-3 / 2) ρ
    let J' := deriv (Real.besselJ (-3 / 2)) ρ; let J'' := deriv (deriv (Real.besselJ (-3 / 2))) ρ
    let A := J' - 3 / (2 * ρ) * J; let B := J'' - 1 / ρ * J' + 3 / (4 * ρ ^ 2) * J
    besselModifHarmVRho 1 (x 0, ρ) = Real.exp (x 0) * ρ ^ (-3 / 2 : ℝ) * A ∧
      partialRho (besselModifHarmVRho 1) (x 0, ρ) =
        Real.exp (x 0) * ρ ^ (-3 / 2 : ℝ) * (J'' - 3 / ρ * J' + 15 / (4 * ρ ^ 2) * J) ∧
      ((jacobianMatrix (meridionalVectorField (besselModifHarmV0 1) (besselModifHarmVRho 1))
          x).charpoly.IsRoot μ ↔ μ = (Real.exp (x 0) / (ρ ^ 2 * Real.sqrt ρ)) * A ∨
        μ = -2 * (Real.exp (x 0) / (ρ ^ 2 * Real.sqrt ρ)) * A +
          (Real.exp (x 0) / (ρ * Real.sqrt ρ)) * Real.sqrt (A ^ 2 + B ^ 2) ∨
        μ = -2 * (Real.exp (x 0) / (ρ ^ 2 * Real.sqrt ρ)) * A -
          (Real.exp (x 0) / (ρ * Real.sqrt ρ)) * Real.sqrt (A ^ 2 + B ^ 2)) ∧
      (IsDegeneratePoint (meridionalVectorField (besselModifHarmV0 1) (besselModifHarmVRho 1)) x ↔
        A = 0 ∨ (1 - 4 / ρ ^ 2) * A ^ 2 + B ^ 2 = 0) := by
  dsimp only; have h1 := partialRho_besselModifHarmVRho one_pos hx (x 0)
  have h2 := isRoot_charpoly_besselModifHarm_iff one_pos hx μ
  have h3 := isDegeneratePoint_besselModifHarm_iff one_pos hx
  dsimp only at h2 h3; simp only [one_mul, one_pow, mul_one] at h1 h2 h3
  exact ⟨by simp [besselModifHarmVRho_def], h1, h2, h3⟩

/-- For every $\breve{\beta} > 0$, the Bessel $J_{-3/2}$ meridional vector field defines a
$(-2)$-meridional mapping of the second kind on the positive spatial octant. -/
theorem isAlphaMeridMappingSecondKindOn_besselModifHarm_posOctant {β : ℝ} (hβ : 0 < β) :
    IsAlphaMeridMappingSecondKindOn (-2)
      (meridionalVectorField (besselModifHarmV0 β) (besselModifHarmVRho β))
      {x | 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3} := by
  obtain ⟨hopen, hsc, hne0⟩ := positiveOctant4D_open_simplyConnected
  have hV_c1 := contDiffOn_meridionalVectorField (Λ := {x | 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3})
    (fun x hx ↦ cylRho_pos_of_three_pos hx.2.2)
    (fun x hx ↦ (contDiffAt_besselModifHarmV0_VRho hβ (cylRho_pos_of_three_pos hx.2.2) (x 0)).1)
    (fun x hx ↦ (contDiffAt_besselModifHarmV0_VRho hβ (cylRho_pos_of_three_pos hx.2.2) (x 0)).2)
  refine ⟨hopen, hsc, by norm_num, (contDiff_quatConjVec.of_le le_top).comp_contDiffOn hV_c1,
    fun x hx ↦ ⟨hne0 x hx, (isAlphaAxialCRAt_quatConjVec_iff _ _ _).mpr
      (isAlphaAxialFieldAt_besselModifHarm hβ (cylRho_pos_of_three_pos hx.2.2)),
      isAxialSymmAt_iff_quatConjVec.mpr (isAxialSymmAt_meridionalVectorField _ _ x)⟩⟩

/-- Counterexample at $\breve{\beta} = 2$, $x_0 = 0$, $\rho = \pi / 2$ witnessing that
`partialRho (besselModifHarmPotential 2) (0, π / 2)` differs from the unscaled expression. -/
theorem partialRho_besselModifHarmPotential_unscaled_counterexample :
    let β : ℝ := 2; let x₀ : ℝ := 0; let ρ : ℝ := Real.pi / 2
    0 < β ∧ 0 < ρ ∧ IsGASPEAt (-2) (besselModifHarmPotential β) (x₀, ρ) ∧
      partialRho (besselModifHarmPotential β) (x₀, ρ) ≠
        Real.exp (β * x₀) * ρ ^ (-3 / 2 : ℝ) * (deriv (Real.besselJ (-3 / 2)) (β * ρ) -
          3 / (2 * ρ) * Real.besselJ (-3 / 2) (β * ρ)) := by
  dsimp only; have hpi : 0 < Real.pi := Real.pi_pos; have hρ : 0 < Real.pi / 2 := half_pos hpi
  refine ⟨two_pos, hρ, isGASPEAt_besselModifHarmPotential two_pos hρ 0, ?_⟩
  rw [partialRho_besselModifHarmPotential two_pos hρ 0, besselModifHarmVRho_def]; dsimp only
  rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring]; intro heq
  have hpref := mul_pos (Real.exp_pos (2 * 0)) (Real.rpow_pos_of_pos hρ (-3 / 2 : ℝ))
  have hd_zero : deriv (Real.besselJ (-3 / 2)) Real.pi = 0 := by
    linarith [mul_left_cancel₀ hpref.ne' heq]
  have hJ_m12 : Real.besselJ (-1 / 2) Real.pi = -Real.sqrt (2 / Real.pi ^ 2) := by
    rw [Real.besselJ_neg_one_half hpi, Real.cos_pi, mul_neg_one, sq]
  have hrec := Real.two_mul_self_mul_besselJ (-1 / 2) Real.pi
  rw [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    Real.besselJ_one_half hpi, Real.sin_pi, mul_zero, mul_zero, add_zero] at hrec
  have hJ_m32 : Real.besselJ (-3 / 2) Real.pi = Real.sqrt (2 / Real.pi ^ 2) / Real.pi :=
    (eq_div_iff hpi.ne').mpr (by linarith [hrec, hJ_m12])
  have hd_val : deriv (Real.besselJ (-3 / 2)) Real.pi =
      Real.sqrt (2 / Real.pi ^ 2) * (1 - 3 / (2 * Real.pi ^ 2)) := by
    rw [Real.deriv_besselJ (-3 / 2) hpi, show (-3 / 2 : ℝ) + 1 = -1 / 2 by norm_num,
      hJ_m32, hJ_m12]; ring
  have hdiv_lt : 3 / (2 * Real.pi ^ 2) < 1 := (div_lt_one (by positivity : (0 : ℝ) <
    2 * Real.pi ^ 2)).mpr (by nlinarith [Real.two_le_pi])
  linarith [mul_pos (Real.sqrt_pos.mpr (by positivity : 0 < 2 / Real.pi ^ 2))
    (show 0 < 1 - 3 / (2 * Real.pi ^ 2) by linarith)]

end Papers.arxiv_2111_01580
