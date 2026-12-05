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

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Four-Dimensional Harmonic Meridional Mappings and Harmonic Potential Gradient Systems

Formalization of Section 6 of `arXiv:2111.01580v2`: harmonic ($\alpha = 0$) meridional Vekua and
vector-field systems, harmonic potential meridional vector fields in $\mathbb{R}^4$ and their
equivalence with $(R_4)$, GASPE ($\alpha = 0$), and conjugate GASPE ($\alpha = 0$); the symmetric
harmonic meridional Jacobian matrix, principal invariants, depressed quartic characteristic
polynomial, eigenvalues, and degenerate points; four-dimensional harmonic meridional mappings of
the first and second kind; and the Bessel $J_{-1/2}$ harmonic potential model.

## Main declarations

* Harmonic meridional systems and lift: `IsHarmonicVekuaMeridAt`, `IsHarmonicMeridFieldSysAt`,
  `isHarmonicMeridFieldSysAt_neg_iff`, `isHarmonicVekuaMeridAt_neg_iff`, `harmonicMeridField`,
  `gradient_meridionalPotential_eq_harmonicMeridField`, `contDiffAt_harmonicMeridField`,
  `isStaticPotentialFieldAt_one_harmonicMeridField_iff`, `isRieszSystemAt_harmonicMeridField_iff`,
  `isGASPEAt_zero_harmonicMerid_iff`, `isConjugateGASPEAt_zero_harmonicMerid_iff`,
  `laplacian_harmonicMeridPotential_eq_zero_iff`, `isGASPEAt_zero_iff_isHarmonicMeridFieldSysAt`,
  `isGASPEAt_zero_and_conjugate_of_harmonicMeridStokesBeltrami`.
* Harmonic meridional Jacobian and Corollary 6.1: `harmonicMeridJacobian`,
  `harmonicMeridJacobian_isSymm`, `jacobianMatrix_harmonicMeridField_eq`,
  `jacobianMatrix_harmonicMeridField_isSymm`, `principalInvariant1_harmonicMeridJacobian`,
  `principalInvariant2_harmonicMeridJacobian`, `principalInvariant3_harmonicMeridJacobian`,
  `principalInvariant4_harmonicMeridJacobian`, `charpoly_harmonicMeridJacobian_depressed`,
  `charpoly_harmonicMeridJacobian_factored`, `harmonicMeridEigenvalue_charpoly_isRoot_iff`,
  `isDegeneratePoint_harmonicMeridField_iff`, `isOpen_and_isSimplyConnected_harmonicMeridOctant`.
* Definition 6.2 mappings: `IsHarmonicMeridMappingFirstKindOn`,
  `IsHarmonicMeridMappingSecondKindOn`, `isHarmonicMeridMappingSecondKindOn_quatConjVec_iff`,
  `isHarmonicMeridMappingSecondKindOn_iff_static`, `isHarmonicMeridMappingFirstKindOn_of_vekua`,
  `harmonicMeridRadialSlice`, `jacobianMatrix_eq_harmonicMeridJacobian_of_secondKind`,
  `degenerateSet_eq_harmonicMeridJacobian_of_secondKind`, `degenerateSet_harmonicMeridField_eq`,
  `isHarmonicMeridMappingFirstKindOn_quadric_octant`,
  `isHarmonicMeridMappingSecondKindOn_quadric_octant`.
* Bessel $J_{-1/2}$ model: `besselNegHalfPotential`, `besselNegHalfV0`, `besselNegHalfVRho`,
  `besselNegHalfScalarPotential`, `besselNegHalfField`, `contDiffAt_besselNegHalfPotential`,
  `isGASPEAt_zero_besselNegHalfPotential`, `laplacian_besselNegHalfScalarPotential`,
  `partialX0_besselNegHalfPotential`, `partialRho_besselNegHalfPotential`,
  `gradient_besselNegHalfScalarPotential`, `partialX0_besselNegHalfVRho`,
  `partialRho_besselNegHalfVRho`, `isHarmonicMeridFieldSysAt_besselNegHalf`,
  `isStaticPotentialFieldAt_besselNegHalfField`, `eigenvalues_besselNegHalfField_iff`,
  `isDegeneratePoint_besselNegHalfField_iff`, `besselNegHalf_unit_specialization`,
  `isHarmonicMeridMappingFirstKindOn_besselNegHalf_octant`,
  `isHarmonicMeridMappingSecondKindOn_besselNegHalf_octant`,
  `besselNegHalf_unscaled_partialRho_counterexample`.

## Source correspondence

Formalizes Section 6 (`\label{Jacobian-merid-4-0}`, `\label{character lambda-4}`,
`\label{incomplete lambda-4}`, `\label{incomplete degenerate-4}`, Corollary 6.1, Definition 6.2,
and the Bessel $J_{-1/2}$ Example) of Dmitry Bryukhov, *Potential Vector Fields in $\mathbb{R}^4$
and New Generalizations of the Cauchy-Riemann System*, `arXiv:2111.01580v2`.

## Formalization notes

* In the Bessel $J_{-1/2}$ Example (`Bryukhov_arXiv_10_Dec_2021.tex`, lines 1921–1982), radial
  differentiation of $J_{-1/2}(\breve{\beta} \rho)$ omits the chain-rule factors $\breve{\beta}$ and
  $\breve{\beta}^2$ when $\breve{\beta} \neq 1$ (`partialRho_besselNegHalfPotential` to
  `besselNegHalf_unit_specialization`, refuted at $(\breve{\beta}, x_0, \rho) = (2, 0, \pi / 2)$ in
  `besselNegHalf_unscaled_partialRho_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2111_01580

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace Polynomial

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide

private lemma vec4_eq_sum_single (a₀ a₁ a₂ a₃ : ℝ) :
    (WithLp.toLp 2 ![a₀, a₁, a₂, a₃] : EuclideanSpace ℝ (Fin 4)) =
      a₀ • EuclideanSpace.single 0 1 + a₁ • EuclideanSpace.single 1 1 +
        a₂ • EuclideanSpace.single 2 1 + a₃ • EuclideanSpace.single 3 1 := by
  ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp

/-! ### 1. Harmonic ($\alpha = 0$) Meridional Systems, Vector-Field Lift, and GASPE -/

/-- Harmonic ($\alpha = 0$) meridional Vekua system at $p = (x_0, \rho)$. -/
def IsHarmonicVekuaMeridAt (u₀ uρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  p.2 * (partialX0 u₀ p - partialRho uρ p) - 2 * uρ p = 0 ∧ partialRho u₀ p = -partialX0 uρ p

/-- Definitional unfolding of `IsHarmonicVekuaMeridAt`. -/
theorem isHarmonicVekuaMeridAt_def (u₀ uρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    IsHarmonicVekuaMeridAt u₀ uρ p ↔
      p.2 * (partialX0 u₀ p - partialRho uρ p) - 2 * uρ p = 0 ∧
        partialRho u₀ p = -partialX0 uρ p := Iff.rfl

/-- Harmonic ($\alpha = 0$) meridional vector-field system at $p = (x_0, \rho)$. -/
def IsHarmonicMeridFieldSysAt (V₀ Vρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  p.2 * (partialX0 V₀ p + partialRho Vρ p) + 2 * Vρ p = 0 ∧ partialRho V₀ p = partialX0 Vρ p

/-- Definitional unfolding of `IsHarmonicMeridFieldSysAt`. -/
theorem isHarmonicMeridFieldSysAt_def (V₀ Vρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    IsHarmonicMeridFieldSysAt V₀ Vρ p ↔
      p.2 * (partialX0 V₀ p + partialRho Vρ p) + 2 * Vρ p = 0 ∧
        partialRho V₀ p = partialX0 Vρ p := Iff.rfl

private lemma partialX0_neg_local (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX0 (fun q ↦ -f q) p = -partialX0 f p := by
  rw [partialX0_def, partialX0_def]; exact deriv.neg

private lemma partialRho_neg_local (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialRho (fun q ↦ -f q) p = -partialRho f p := by
  rw [partialRho_def, partialRho_def]; exact deriv.neg

/-- Equivalence between `IsHarmonicMeridFieldSysAt` for $(u_0, -u_\rho)$ and
`IsHarmonicVekuaMeridAt` for $(u_0, u_\rho)$. -/
theorem isHarmonicMeridFieldSysAt_neg_iff (u₀ uρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    IsHarmonicMeridFieldSysAt u₀ (fun q ↦ -uρ q) p ↔ IsHarmonicVekuaMeridAt u₀ uρ p := by
  rw [isHarmonicMeridFieldSysAt_def, isHarmonicVekuaMeridAt_def,
    partialX0_neg_local, partialRho_neg_local]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩

/-- Equivalence between `IsHarmonicVekuaMeridAt` for $(V_0, -V_\rho)$ and
`IsHarmonicMeridFieldSysAt` for $(V_0, V_\rho)$. -/
theorem isHarmonicVekuaMeridAt_neg_iff (V₀ Vρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    IsHarmonicVekuaMeridAt V₀ (fun q ↦ -Vρ q) p ↔ IsHarmonicMeridFieldSysAt V₀ Vρ p := by
  rw [isHarmonicVekuaMeridAt_def, isHarmonicMeridFieldSysAt_def,
    partialX0_neg_local, partialRho_neg_local]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Four-dimensional meridional vector field lift
$(V_0(x_0, \rho), \frac{x_1}{\rho} V_\rho, \frac{x_2}{\rho} V_\rho, \frac{x_3}{\rho} V_\rho)$. -/
noncomputable def harmonicMeridField (V₀ Vρ : ℝ × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  let p := (x 0, cylRho x)
  WithLp.toLp 2 ![V₀ p, x 1 / cylRho x * Vρ p, x 2 / cylRho x * Vρ p, x 3 / cylRho x * Vρ p]

/-- Definitional unfolding of `harmonicMeridField`. -/
theorem harmonicMeridField_def (V₀ Vρ : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    harmonicMeridField V₀ Vρ x =
      WithLp.toLp 2 ![V₀ (x 0, cylRho x), x 1 / cylRho x * Vρ (x 0, cylRho x),
        x 2 / cylRho x * Vρ (x 0, cylRho x), x 3 / cylRho x * Vρ (x 0, cylRho x)] := rfl

@[simp, grind =] theorem harmonicMeridField_zero (V₀ Vρ : ℝ × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : harmonicMeridField V₀ Vρ x 0 = V₀ (x 0, cylRho x) := rfl
@[simp, grind =] theorem harmonicMeridField_one (V₀ Vρ : ℝ × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    harmonicMeridField V₀ Vρ x 1 = x 1 / cylRho x * Vρ (x 0, cylRho x) := rfl
@[simp, grind =] theorem harmonicMeridField_two (V₀ Vρ : ℝ × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    harmonicMeridField V₀ Vρ x 2 = x 2 / cylRho x * Vρ (x 0, cylRho x) := rfl
@[simp, grind =] theorem harmonicMeridField_three (V₀ Vρ : ℝ × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    harmonicMeridField V₀ Vρ x 3 = x 3 / cylRho x * Vρ (x 0, cylRho x) := rfl

/-- Spatial component formula for `harmonicMeridField` when `m ≠ 0`. -/
theorem harmonicMeridField_coord_pos (V₀ Vρ : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4))
    {m : Fin 4} (hm : m ≠ 0) :
    harmonicMeridField V₀ Vρ x m = x m / cylRho x * Vρ (x 0, cylRho x) := by
  rcases fin4_cases m with rfl | rfl | rfl | rfl <;> [exact absurd rfl hm; rfl; rfl; rfl]

@[simp] theorem quatConjVec_harmonicMeridField (u₀ uρ : ℝ × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    quatConjVec (harmonicMeridField u₀ uρ x) = harmonicMeridField u₀ (fun q ↦ -uρ q) x := by
  ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp

/-- Every meridional lift `harmonicMeridField V₀ Vρ` satisfies axial symmetry at `x`. -/
theorem isAxialSymmAt_harmonicMeridField (V₀ Vρ : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    IsAxialSymmAt (harmonicMeridField V₀ Vρ) x := by
  change _ * x 2 = _ * x 1 ∧ _ * x 3 = _ * x 1 ∧ _ * x 3 = _ * x 2
  rw [harmonicMeridField_one, harmonicMeridField_two, harmonicMeridField_three]
  exact ⟨by ring, by ring, by ring⟩

/-- Outside the $x_0$-axis (`0 < cylRho x`), `gradient (fun y ↦ g (y 0, cylRho y)) x` equals
`harmonicMeridField (partialX0 g) (partialRho g) x`. -/
theorem gradient_meridionalPotential_eq_harmonicMeridField {g : ℝ × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (hg : DifferentiableAt ℝ g (x 0, cylRho x)) :
    gradient (fun y ↦ g (y 0, cylRho y)) x =
      harmonicMeridField (partialX0 g) (partialRho g) x := by
  obtain ⟨h0, hm, -⟩ := gradient_meridionalPotential hx hg
  ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl
  · simpa using h0
  · simpa [mul_comm] using hm 1 (by decide)
  · simpa [mul_comm] using hm 2 (by decide)
  · simpa [mul_comm] using hm 3 (by decide)

/-- Smoothness transfer: if `0 < cylRho x` and `V₀, Vρ` are $C^n$ at `(x 0, cylRho x)`, then
`harmonicMeridField V₀ Vρ` is $C^n$ at `x`. -/
theorem contDiffAt_harmonicMeridField {n : WithTop ℕ∞} {V₀ Vρ : ℝ × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (hV₀ : ContDiffAt ℝ n V₀ (x 0, cylRho x)) (hVρ : ContDiffAt ℝ n Vρ (x 0, cylRho x)) :
    ContDiffAt ℝ n (harmonicMeridField V₀ Vρ) x := by
  have hρn : ContDiffAt ℝ n cylRho x := (contDiffAt_cylRho hx).of_le le_top
  have hmerid := (EuclideanSpace.proj (𝕜 := ℝ) 0).contDiff.contDiffAt.prodMk hρn
  have hc0 := hV₀.comp x hmerid
  have hcm (m : Fin 4) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) m).contDiff.contDiffAt.div hρn hx.ne').mul (hVρ.comp x hmerid)
  rw [show harmonicMeridField V₀ Vρ = fun y ↦
      V₀ (y 0, cylRho y) • EuclideanSpace.single 0 1 +
        (y 1 / cylRho y * Vρ (y 0, cylRho y)) • EuclideanSpace.single 1 1 +
        (y 2 / cylRho y * Vρ (y 0, cylRho y)) • EuclideanSpace.single 2 1 +
        (y 3 / cylRho y * Vρ (y 0, cylRho y)) • EuclideanSpace.single 3 1 from
    funext fun _ ↦ vec4_eq_sum_single _ _ _ _]
  exact (((hc0.smul contDiffAt_const).add ((hcm 1).smul contDiffAt_const)).add
    ((hcm 2).smul contDiffAt_const)).add ((hcm 3).smul contDiffAt_const)

private lemma hasFDerivAt_merid_pair_comp {f : ℝ × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : 0 < cylRho x) (hf : DifferentiableAt ℝ f (x 0, cylRho x)) :
    HasFDerivAt (fun y ↦ f (y 0, cylRho y))
      (partialX0 f (x 0, cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        partialRho f (x 0, cylRho x) •
          ((x 1 / cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) 1 +
            (x 2 / cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) 2 +
            (x 3 / cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) 3)) x := by
  let P (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  let Lρ := (x 1 / cylRho x) • P 1 + (x 2 / cylRho x) • P 2 + (x 3 / cylRho x) • P 3
  refine (hf.hasFDerivAt.comp x (hasFDerivAt_meridionalMap hx)).congr_fderiv ?_
  ext v
  have hv : ((P 0 v, Lρ v) : ℝ × ℝ) = P 0 v • (1, 0) + Lρ v • (0, 1) := by ext <;> simp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
    smul_apply, smul_eq_mul]
  change (fderiv ℝ f (x 0, cylRho x)) (P 0 v, Lρ v) = _
  rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← partialX0_eq_fderiv hf, ← partialRho_eq_fderiv hf]
  simp only [Lρ, P, add_apply, smul_apply, smul_eq_mul, div_eq_mul_inv]; ring

private lemma partialDeriv_harmonicMeridField_zero {V₀ Vρ : ℝ × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (hV₀ : DifferentiableAt ℝ V₀ (x 0, cylRho x)) (m : Fin 4) :
    partialDeriv (fun y ↦ harmonicMeridField V₀ Vρ y 0) m x =
      if m = 0 then partialX0 V₀ (x 0, cylRho x)
      else partialRho V₀ (x 0, cylRho x) * (x m / cylRho x) := by
  rw [show (fun y ↦ harmonicMeridField V₀ Vρ y 0) = fun y ↦ V₀ (y 0, cylRho y) from rfl,
    partialDeriv_of_hasFDerivAt (hasFDerivAt_merid_pair_comp hx hV₀) m]
  rcases fin4_cases m with rfl | rfl | rfl | rfl <;> simp

private lemma partialDeriv_harmonicMeridField_pos {V₀ Vρ : ℝ × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (hVρ : DifferentiableAt ℝ Vρ (x 0, cylRho x)) {l : Fin 4} (hl : l ≠ 0) (m : Fin 4) :
    partialDeriv (fun y ↦ harmonicMeridField V₀ Vρ y l) m x =
      if m = 0 then partialX0 Vρ (x 0, cylRho x) * (x l / cylRho x)
      else if l = m then
        partialRho Vρ (x 0, cylRho x) * (x l ^ 2 / cylRho x ^ 2) +
          (Vρ (x 0, cylRho x) / cylRho x) * ((cylRho x ^ 2 - x l ^ 2) / cylRho x ^ 2)
      else (partialRho Vρ (x 0, cylRho x) - Vρ (x 0, cylRho x) / cylRho x) *
        (x l * x m / cylRho x ^ 2) := by
  have hinv := (hasDerivAt_inv hx.ne').comp_hasFDerivAt x (hasFDerivAt_cylRho hx)
  have hprod : HasFDerivAt (fun y ↦ harmonicMeridField V₀ Vρ y l) _ x :=
    (((hasFDerivAt_coord l x).mul hinv).mul
      (hasFDerivAt_merid_pair_comp hx hVρ)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        dsimp only [Pi.mul_apply, Function.comp_apply]
        rw [harmonicMeridField_coord_pos V₀ Vρ y hl, div_eq_mul_inv])
  rw [partialDeriv_of_hasFDerivAt hprod m]
  simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply, Function.comp_apply,
    EuclideanSpace.coe_proj, PiLp.single_apply, Fin.isValue]
  rcases fin4_cases l with rfl | rfl | rfl | rfl
  · exact absurd rfl hl
  all_goals
    rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] <;>
      field_simp [hx.ne'] <;> ring

/-- Outside the $x_0$-axis (`0 < cylRho x`), `harmonicMeridField V₀ Vρ` satisfies the
constant-weight static potential field system at `x` iff `(V₀, Vρ)` satisfies
`IsHarmonicMeridFieldSysAt` at `(x 0, cylRho x)`. -/
theorem isStaticPotentialFieldAt_one_harmonicMeridField_iff {V₀ Vρ : ℝ × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (hV₀ : DifferentiableAt ℝ V₀ (x 0, cylRho x)) (hVρ : DifferentiableAt ℝ Vρ (x 0, cylRho x)) :
    IsStaticPotentialFieldAt (fun _ ↦ 1) (harmonicMeridField V₀ Vρ) x ↔
      IsHarmonicMeridFieldSysAt V₀ Vρ (x 0, cylRho x) := by
  have hdiv : divergence (harmonicMeridField V₀ Vρ) x =
      (cylRho x * (partialX0 V₀ (x 0, cylRho x) + partialRho Vρ (x 0, cylRho x)) +
        2 * Vρ (x 0, cylRho x)) / cylRho x := by
    rw [divergence_def, Fin.sum_univ_four, partialDeriv_harmonicMeridField_zero hx hV₀ 0,
      partialDeriv_harmonicMeridField_pos hx hVρ (by decide) 1,
      partialDeriv_harmonicMeridField_pos hx hVρ (by decide) 2,
      partialDeriv_harmonicMeridField_pos hx hVρ (by decide) 3]
    simp only [↓reduceIte, Fin.reduceEq]; field_simp [hx.ne']
    rw [show cylRho x ^ 3 = cylRho x * cylRho x ^ 2 by ring, cylRho_sq x]; ring
  change (divergence (fun y ↦ (1 : ℝ) • harmonicMeridField V₀ Vρ y) x = 0 ∧
      ∀ l m : Fin 4, partialDeriv (fun y ↦ harmonicMeridField V₀ Vρ y l) m x =
        partialDeriv (fun y ↦ harmonicMeridField V₀ Vρ y m) l x) ↔ _
  rw [show (fun y ↦ (1 : ℝ) • harmonicMeridField V₀ Vρ y) = harmonicMeridField V₀ Vρ from
      funext fun _ ↦ one_smul ℝ _, hdiv, div_eq_zero_iff, or_iff_left hx.ne',
    isHarmonicMeridFieldSysAt_def]
  constructor
  · rintro ⟨heq, hcurl⟩
    have hne0 : x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ x 3 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hx.ne' (sq_eq_zero_iff.mp (by rw [cylRho_sq, h0.1, h0.2.1, h0.2.2]; ring))
    have h0m (m : Fin 4) (hm : m ≠ 0) :
        partialRho V₀ (x 0, cylRho x) * (x m / cylRho x) =
          partialX0 Vρ (x 0, cylRho x) * (x m / cylRho x) := by
      have hc := hcurl 0 m
      rw [partialDeriv_harmonicMeridField_zero hx hV₀ m,
        partialDeriv_harmonicMeridField_pos hx hVρ hm 0] at hc
      simpa [hm] using hc
    rcases hne0 with hx1 | hx2 | hx3
    · exact ⟨heq, mul_right_cancel₀ (div_ne_zero hx1 hx.ne') (h0m 1 (by decide))⟩
    · exact ⟨heq, mul_right_cancel₀ (div_ne_zero hx2 hx.ne') (h0m 2 (by decide))⟩
    · exact ⟨heq, mul_right_cancel₀ (div_ne_zero hx3 hx.ne') (h0m 3 (by decide))⟩
  · rintro ⟨heq, hmixed⟩
    refine ⟨heq, fun l m ↦ ?_⟩
    by_cases hl : l = 0 <;> by_cases hm : m = 0
    · subst hl; subst hm; rfl
    · subst hl; rw [partialDeriv_harmonicMeridField_zero hx hV₀ m,
        partialDeriv_harmonicMeridField_pos hx hVρ hm 0]; simp [hm, hmixed]
    · subst hm; rw [partialDeriv_harmonicMeridField_pos hx hVρ hl 0,
        partialDeriv_harmonicMeridField_zero hx hV₀ l]; simp [hl, hmixed]
    · rw [partialDeriv_harmonicMeridField_pos hx hVρ hl m,
        partialDeriv_harmonicMeridField_pos hx hVρ hm l]
      by_cases hlm : l = m <;> simp [hl, hm, hlm, Ne.symm, mul_comm (x l) (x m)]

/-- Outside the $x_0$-axis (`0 < cylRho x`), `harmonicMeridField u₀ uρ` satisfies $(R_4)$ at `x`
iff `(u₀, uρ)` satisfies `IsHarmonicVekuaMeridAt` at `(x 0, cylRho x)`. -/
theorem isRieszSystemAt_harmonicMeridField_iff {u₀ uρ : ℝ × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (hu₀ : DifferentiableAt ℝ u₀ (x 0, cylRho x)) (huρ : DifferentiableAt ℝ uρ (x 0, cylRho x)) :
    IsRieszSystemAt (harmonicMeridField u₀ uρ) x ↔
      IsHarmonicVekuaMeridAt u₀ uρ (x 0, cylRho x) := by
  have hd0 := (hasFDerivAt_merid_pair_comp hx hu₀).differentiableAt
  have hdρ := (hasFDerivAt_merid_pair_comp hx huρ).differentiableAt
  have hρi := (hasFDerivAt_cylRho hx).differentiableAt.inv hx.ne'
  have hdm (m : Fin 4) : DifferentiableAt ℝ (fun y ↦ y m / cylRho y * uρ (y 0, cylRho y)) x :=
    (((hasFDerivAt_coord m x).differentiableAt.mul hρi).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (div_eq_mul_inv (y m) (cylRho y)).symm)).mul hdρ
  have hdiff_u : DifferentiableAt ℝ (harmonicMeridField u₀ uρ) x := by
    rw [show harmonicMeridField u₀ uρ = fun y ↦
        u₀ (y 0, cylRho y) • EuclideanSpace.single 0 1 +
          (y 1 / cylRho y * uρ (y 0, cylRho y)) • EuclideanSpace.single 1 1 +
          (y 2 / cylRho y * uρ (y 0, cylRho y)) • EuclideanSpace.single 2 1 +
          (y 3 / cylRho y * uρ (y 0, cylRho y)) • EuclideanSpace.single 3 1 from
      funext fun _ ↦ vec4_eq_sum_single _ _ _ _]
    exact (((hd0.smul_const _).add ((hdm 1).smul_const _)).add
      ((hdm 2).smul_const _)).add ((hdm 3).smul_const _)
  rw [isRieszSystemAt_iff_static hdiff_u,
    show (fun y ↦ quatConjVec (harmonicMeridField u₀ uρ y)) =
      harmonicMeridField u₀ (fun q ↦ -uρ q) from funext (quatConjVec_harmonicMeridField u₀ uρ),
    isStaticPotentialFieldAt_one_harmonicMeridField_iff hx hu₀
      (show DifferentiableAt ℝ (fun q ↦ -uρ q) _ from huρ.neg),
    isHarmonicMeridFieldSysAt_neg_iff]

/-- Harmonic ($\alpha = 0$) form of GASPE. -/
theorem isGASPEAt_zero_harmonicMerid_iff (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    IsGASPEAt 0 g p ↔
      p.2 * (partialX0 (partialX0 g) p + partialRho (partialRho g) p) + 2 * partialRho g p = 0 := by
  rw [isGASPEAt_def]; constructor <;> intro h <;> linarith

/-- Conjugate harmonic ($\alpha = 0$) form of GASPE. -/
theorem isConjugateGASPEAt_zero_harmonicMerid_iff (gHat : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    IsConjugateGASPEAt 0 gHat p ↔
      p.2 * (partialX0 (partialX0 gHat) p + partialRho (partialRho gHat) p) -
        2 * partialRho gHat p = 0 := by
  rw [isConjugateGASPEAt_def]; constructor <;> intro h <;> linarith

/-- Outside the $x_0$-axis (`0 < cylRho x`), a $C^2$ meridional potential $g(y_0, \rho(y))$ is
harmonic in $\mathbb{R}^4$ iff `IsGASPEAt 0 g (x 0, cylRho x)`. -/
theorem laplacian_harmonicMeridPotential_eq_zero_iff {g : ℝ × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) (hg : ContDiffAt ℝ 2 g (x 0, cylRho x)) :
    Laplacian.laplacian (fun y ↦ g (y 0, cylRho y)) x = 0 ↔ IsGASPEAt 0 g (x 0, cylRho x) := by
  rw [← isAxialWeinstein_meridionalPotential_iff_isGASPEAt 0 hx hg]
  change _ ↔ (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * Laplacian.laplacian (fun y ↦ g (y 0, cylRho y)) x -
    0 * _ = 0
  rw [zero_mul, sub_zero, ← cylRho_sq, mul_eq_zero, or_iff_right (pow_ne_zero 2 hx.ne')]

/-- For $g$ of class $C^2$ at `p`, `IsGASPEAt 0 g p` is equivalent to
`IsHarmonicMeridFieldSysAt (partialX0 g) (partialRho g) p`. -/
theorem isGASPEAt_zero_iff_isHarmonicMeridFieldSysAt {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hg : ContDiffAt ℝ 2 g p) :
    IsGASPEAt 0 g p ↔ IsHarmonicMeridFieldSysAt (partialX0 g) (partialRho g) p := by
  rw [isGASPEAt_zero_harmonicMerid_iff, isHarmonicMeridFieldSysAt_def]
  exact ⟨fun h ↦ ⟨h, (partialX0_partialRho_comm hg).symm⟩, fun h ↦ h.1⟩

/-- If $C^2$ functions $(g, \hat{g})$ satisfy the $\alpha = 0$ Stokes–Beltrami system near $p$
(`0 < p.2`), then $g$ satisfies `IsGASPEAt 0` and $\hat{g}$ satisfies `IsConjugateGASPEAt 0`. -/
theorem isGASPEAt_zero_and_conjugate_of_harmonicMeridStokesBeltrami {g gHat : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hp : 0 < p.2) (hg : ContDiffAt ℝ 2 g p) (hgHat : ContDiffAt ℝ 2 gHat p)
    (hsb : ∀ᶠ q in 𝓝 p, IsGenStokesBeltramiAt 0 g gHat q) :
    IsGASPEAt 0 g p ∧ IsConjugateGASPEAt 0 gHat p :=
  isGASPEAt_of_isGenStokesBeltrami hp hg hgHat hsb

/-! ### 2. Harmonic Meridional Jacobian Matrix, Principal Invariants, and Eigenvalues -/

/-- Symmetric $4 \times 4$ harmonic ($\alpha = 0$) meridional Jacobian matrix in terms of $V_\rho$,
$\partial_{x_0} V_\rho$, and $\partial_\rho V_\rho$. -/
noncomputable def harmonicMeridJacobian (Vρ : ℝ × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  let ρ := cylRho x; let p := (x 0, ρ); let q := Vρ p / ρ
  Matrix.of fun l m ↦
    if l = 0 then (if m = 0 then -partialRho Vρ p - 2 * q else partialX0 Vρ p * (x m / ρ))
    else if m = 0 then partialX0 Vρ p * (x l / ρ)
    else if l = m then
      partialRho Vρ p * (x l ^ 2 / ρ ^ 2) + q * ((if l = 1 then x 2 ^ 2 + x 3 ^ 2
        else if l = 2 then x 1 ^ 2 + x 3 ^ 2 else x 1 ^ 2 + x 2 ^ 2) / ρ ^ 2)
    else (partialRho Vρ p - q) * (x l * x m / ρ ^ 2)

/-- Definitional unfolding of `harmonicMeridJacobian`. -/
theorem harmonicMeridJacobian_def (Vρ : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    harmonicMeridJacobian Vρ x =
      let ρ := cylRho x; let p := (x 0, ρ); let q := Vρ p / ρ
      Matrix.of fun l m ↦
        if l = 0 then (if m = 0 then -partialRho Vρ p - 2 * q else partialX0 Vρ p * (x m / ρ))
        else if m = 0 then partialX0 Vρ p * (x l / ρ)
        else if l = m then
          partialRho Vρ p * (x l ^ 2 / ρ ^ 2) + q * ((if l = 1 then x 2 ^ 2 + x 3 ^ 2
            else if l = 2 then x 1 ^ 2 + x 3 ^ 2 else x 1 ^ 2 + x 2 ^ 2) / ρ ^ 2)
        else (partialRho Vρ p - q) * (x l * x m / ρ ^ 2) := rfl

/-- `harmonicMeridJacobian Vρ x` is symmetric. -/
theorem harmonicMeridJacobian_isSymm (Vρ : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (harmonicMeridJacobian Vρ x).IsSymm := by
  ext l m; simp only [Matrix.transpose_apply, harmonicMeridJacobian_def, Matrix.of_apply]
  rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases m with rfl | rfl | rfl | rfl <;> simp [mul_comm]

/-- Outside the $x_0$-axis (`0 < cylRho x`), `jacobianMatrix (harmonicMeridField V₀ Vρ) x` equals
`harmonicMeridJacobian Vρ x` under `IsHarmonicMeridFieldSysAt`. -/
theorem jacobianMatrix_harmonicMeridField_eq {V₀ Vρ : ℝ × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : 0 < cylRho x) (hV₀ : DifferentiableAt ℝ V₀ (x 0, cylRho x))
    (hVρ : DifferentiableAt ℝ Vρ (x 0, cylRho x))
    (hsys : IsHarmonicMeridFieldSysAt V₀ Vρ (x 0, cylRho x)) :
    jacobianMatrix (harmonicMeridField V₀ Vρ) x = harmonicMeridJacobian Vρ x := by
  obtain ⟨hdiv, hcurl⟩ := (isHarmonicMeridFieldSysAt_def V₀ Vρ (x 0, cylRho x)).mp hsys
  ext l m; rw [jacobianMatrix_def, Matrix.of_apply, harmonicMeridJacobian_def, Matrix.of_apply]
  by_cases hl : l = 0
  · subst hl; rw [partialDeriv_harmonicMeridField_zero hx hV₀ m]
    by_cases hm : m = 0
    · subst hm; simp only [↓reduceIte]; field_simp [hx.ne']; linarith
    · simp [hm, hcurl]
  · rw [partialDeriv_harmonicMeridField_pos hx hVρ hl m]
    by_cases hm : m = 0
    · subst hm; simp [hl]
    · by_cases hlm : l = m
      · subst hlm; have hsq := cylRho_sq x
        rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
          [exact absurd rfl hl; (simp only [Fin.reduceEq, ↓reduceIte]; rw [hsq]; ring);
            (simp only [Fin.reduceEq, ↓reduceIte]; rw [hsq]; ring);
            (simp only [Fin.reduceEq, ↓reduceIte]; rw [hsq]; ring)]
      · simp [hl, hm, hlm]

/-- Under `IsHarmonicMeridFieldSysAt`, `jacobianMatrix (harmonicMeridField V₀ Vρ) x` is
symmetric. -/
theorem jacobianMatrix_harmonicMeridField_isSymm {V₀ Vρ : ℝ × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (hV₀ : DifferentiableAt ℝ V₀ (x 0, cylRho x)) (hVρ : DifferentiableAt ℝ Vρ (x 0, cylRho x))
    (hsys : IsHarmonicMeridFieldSysAt V₀ Vρ (x 0, cylRho x)) :
    (jacobianMatrix (harmonicMeridField V₀ Vρ) x).IsSymm := by
  rw [jacobianMatrix_harmonicMeridField_eq hx hV₀ hVρ hsys]; exact harmonicMeridJacobian_isSymm Vρ x

private lemma harmonicMeridJacobian_invariants_aux (x : EuclideanSpace ℝ (Fin 4))
    (hx : 0 < cylRho x) (q b c : ℝ) :
    let ρ := cylRho x
    let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun l m ↦
      if l = 0 then (if m = 0 then -c - 2 * q else b * (x m / ρ))
      else if m = 0 then b * (x l / ρ)
      else if l = m then
        c * (x l ^ 2 / ρ ^ 2) + q * ((if l = 1 then x 2 ^ 2 + x 3 ^ 2
          else if l = 2 then x 1 ^ 2 + x 3 ^ 2 else x 1 ^ 2 + x 2 ^ 2) / ρ ^ 2)
      else (c - q) * (x l * x m / ρ ^ 2)
    principalInvariant1 M = 0 ∧
      principalInvariant2 M = -(b ^ 2 + c ^ 2) - 2 * q * c - 3 * q ^ 2 ∧
      principalInvariant3 M = -2 * q * (b ^ 2 + c ^ 2) - 2 * q ^ 2 * (2 * c + q) ∧
      principalInvariant4 M = -q ^ 2 * (b ^ 2 + c ^ 2 + 2 * q * c) := by
  intro ρ M
  have hr : ρ ≠ 0 := hx.ne'
  have h2 : ρ ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := cylRho_sq x
  have h4 : ρ ^ 4 = (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 2 := by
    rw [show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, h2]
  have h6 : ρ ^ 6 = (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 3 := by
    rw [show ρ ^ 6 = (ρ ^ 2) ^ 3 by ring, h2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [principalInvariant1_def]
    simp only [M, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    field_simp [hr]; rw [h2]; ring
  · rw [principalInvariant2_def]
    simp only [M, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    field_simp [hr]; rw [h4, h2]; ring
  · rw [principalInvariant3_def]
    simp only [M, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    field_simp [hr]; rw [h6, h2]; ring
  · rw [principalInvariant4_def]
    simp only [M, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    field_simp [hr]; rw [h6]; ring

/-- First principal invariant (trace) of `harmonicMeridJacobian Vρ x` vanishes (`0 < cylRho x`). -/
theorem principalInvariant1_harmonicMeridJacobian (Vρ : ℝ × ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    principalInvariant1 (harmonicMeridJacobian Vρ x) = 0 :=
  (harmonicMeridJacobian_invariants_aux x hx (Vρ (x 0, cylRho x) / cylRho x)
    (partialX0 Vρ (x 0, cylRho x)) (partialRho Vρ (x 0, cylRho x))).1

/-- Exact second principal invariant of `harmonicMeridJacobian Vρ x` (`0 < cylRho x`). -/
theorem principalInvariant2_harmonicMeridJacobian (Vρ : ℝ × ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    principalInvariant2 (harmonicMeridJacobian Vρ x) =
      -(partialX0 Vρ (x 0, cylRho x) ^ 2 + partialRho Vρ (x 0, cylRho x) ^ 2) -
        2 * (Vρ (x 0, cylRho x) / cylRho x) * partialRho Vρ (x 0, cylRho x) -
        3 * (Vρ (x 0, cylRho x) / cylRho x) ^ 2 :=
  (harmonicMeridJacobian_invariants_aux x hx (Vρ (x 0, cylRho x) / cylRho x)
    (partialX0 Vρ (x 0, cylRho x)) (partialRho Vρ (x 0, cylRho x))).2.1

/-- Exact third principal invariant of `harmonicMeridJacobian Vρ x` (`0 < cylRho x`). -/
theorem principalInvariant3_harmonicMeridJacobian (Vρ : ℝ × ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    principalInvariant3 (harmonicMeridJacobian Vρ x) =
      -2 * (Vρ (x 0, cylRho x) / cylRho x) *
          (partialX0 Vρ (x 0, cylRho x) ^ 2 + partialRho Vρ (x 0, cylRho x) ^ 2) -
        2 * (Vρ (x 0, cylRho x) / cylRho x) ^ 2 *
          (2 * partialRho Vρ (x 0, cylRho x) + Vρ (x 0, cylRho x) / cylRho x) :=
  (harmonicMeridJacobian_invariants_aux x hx (Vρ (x 0, cylRho x) / cylRho x)
    (partialX0 Vρ (x 0, cylRho x)) (partialRho Vρ (x 0, cylRho x))).2.2.1

/-- Exact fourth principal invariant (determinant) of `harmonicMeridJacobian Vρ x`
(`0 < cylRho x`). -/
theorem principalInvariant4_harmonicMeridJacobian (Vρ : ℝ × ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    principalInvariant4 (harmonicMeridJacobian Vρ x) =
      -(Vρ (x 0, cylRho x) / cylRho x) ^ 2 *
        (partialX0 Vρ (x 0, cylRho x) ^ 2 + partialRho Vρ (x 0, cylRho x) ^ 2 +
          2 * (Vρ (x 0, cylRho x) / cylRho x) * partialRho Vρ (x 0, cylRho x)) :=
  (harmonicMeridJacobian_invariants_aux x hx (Vρ (x 0, cylRho x) / cylRho x)
    (partialX0 Vρ (x 0, cylRho x)) (partialRho Vρ (x 0, cylRho x))).2.2.2

/-- Depressed quartic characteristic polynomial of `harmonicMeridJacobian Vρ x` (`0 < cylRho x`). -/
theorem charpoly_harmonicMeridJacobian_depressed (Vρ : ℝ × ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    (harmonicMeridJacobian Vρ x).charpoly =
      Polynomial.X ^ 4 +
        Polynomial.C (principalInvariant2 (harmonicMeridJacobian Vρ x)) * Polynomial.X ^ 2 -
        Polynomial.C (principalInvariant3 (harmonicMeridJacobian Vρ x)) * Polynomial.X +
        Polynomial.C (principalInvariant4 (harmonicMeridJacobian Vρ x)) := by
  rw [charpoly_eq_principalInvariants (harmonicMeridJacobian_isSymm Vρ x),
    principalInvariant1_harmonicMeridJacobian Vρ hx, Polynomial.C_0, zero_mul, sub_zero]

/-- Complete linear factorization of `(harmonicMeridJacobian Vρ x).charpoly` (`0 < cylRho x`). -/
theorem charpoly_harmonicMeridJacobian_factored (Vρ : ℝ × ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    let q := Vρ (x 0, cylRho x) / cylRho x
    let rad := Real.sqrt ((q + partialRho Vρ (x 0, cylRho x)) ^ 2 +
      partialX0 Vρ (x 0, cylRho x) ^ 2)
    (harmonicMeridJacobian Vρ x).charpoly =
      (Polynomial.X - Polynomial.C q) ^ 2 * (Polynomial.X - Polynomial.C (-q + rad)) *
        (Polynomial.X - Polynomial.C (-q - rad)) := by
  dsimp only
  set q := Vρ (x 0, cylRho x) / cylRho x
  set rad := Real.sqrt ((q + partialRho Vρ (x 0, cylRho x)) ^ 2 + partialX0 Vρ (x 0, cylRho x) ^ 2)
  rw [charpoly_harmonicMeridJacobian_depressed Vρ hx,
    principalInvariant2_harmonicMeridJacobian Vρ hx,
    principalInvariant3_harmonicMeridJacobian Vρ hx,
    principalInvariant4_harmonicMeridJacobian Vρ hx]
  apply Polynomial.funext; intro t
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  have hs : rad ^ 2 = (q + partialRho Vρ (x 0, cylRho x)) ^ 2 + partialX0 Vρ (x 0, cylRho x) ^ 2 :=
    Real.sq_sqrt (by positivity)
  linear_combination ((t - q) ^ 2) * hs

/-- Eigenvalue formulas for the Jacobian matrix of a differentiable harmonic meridional vector
field `harmonicMeridField V₀ Vρ` satisfying `IsHarmonicMeridFieldSysAt` (`0 < cylRho x`). -/
theorem harmonicMeridEigenvalue_charpoly_isRoot_iff {V₀ Vρ : ℝ × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (hV₀ : DifferentiableAt ℝ V₀ (x 0, cylRho x)) (hVρ : DifferentiableAt ℝ Vρ (x 0, cylRho x))
    (hsys : IsHarmonicMeridFieldSysAt V₀ Vρ (x 0, cylRho x)) (μ : ℝ) :
    (jacobianMatrix (harmonicMeridField V₀ Vρ) x).charpoly.IsRoot μ ↔
      μ = Vρ (x 0, cylRho x) / cylRho x ∨
      μ = -(Vρ (x 0, cylRho x) / cylRho x) +
        Real.sqrt ((Vρ (x 0, cylRho x) / cylRho x + partialRho Vρ (x 0, cylRho x)) ^ 2 +
          partialX0 Vρ (x 0, cylRho x) ^ 2) ∨
      μ = -(Vρ (x 0, cylRho x) / cylRho x) -
        Real.sqrt ((Vρ (x 0, cylRho x) / cylRho x + partialRho Vρ (x 0, cylRho x)) ^ 2 +
          partialX0 Vρ (x 0, cylRho x) ^ 2) := by
  rw [jacobianMatrix_harmonicMeridField_eq hx hV₀ hVρ hsys, Polynomial.IsRoot.def,
    charpoly_harmonicMeridJacobian_factored Vρ hx]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]; tauto

/-- Degenerate-point criterion for a differentiable harmonic meridional vector field
`harmonicMeridField V₀ Vρ` satisfying `IsHarmonicMeridFieldSysAt` (`0 < cylRho x`). -/
theorem isDegeneratePoint_harmonicMeridField_iff {V₀ Vρ : ℝ × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (hV₀ : DifferentiableAt ℝ V₀ (x 0, cylRho x)) (hVρ : DifferentiableAt ℝ Vρ (x 0, cylRho x))
    (hsys : IsHarmonicMeridFieldSysAt V₀ Vρ (x 0, cylRho x)) :
    IsDegeneratePoint (harmonicMeridField V₀ Vρ) x ↔
      Vρ (x 0, cylRho x) = 0 ∨
        partialX0 Vρ (x 0, cylRho x) ^ 2 + partialRho Vρ (x 0, cylRho x) ^ 2 +
          2 * (Vρ (x 0, cylRho x) / cylRho x) * partialRho Vρ (x 0, cylRho x) = 0 := by
  change (jacobianMatrix (harmonicMeridField V₀ Vρ) x).det = 0 ↔ _
  rw [jacobianMatrix_harmonicMeridField_eq hx hV₀ hVρ hsys,
    ← principalInvariant4_eq_det (harmonicMeridJacobian_isSymm Vρ x),
    principalInvariant4_harmonicMeridJacobian Vρ hx, neg_mul, neg_eq_zero, mul_eq_zero,
    sq_eq_zero_iff, div_eq_zero_iff, or_iff_left hx.ne']

/-- The positive spatial octant $\{x \in \mathbb{R}^4 \mid 0 < x_1 \land 0 < x_2 \land 0 < x_3\}$
is open and simply connected. -/
theorem isOpen_and_isSimplyConnected_harmonicMeridOctant :
    IsOpen {x : EuclideanSpace ℝ (Fin 4) | 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3} ∧
      IsSimplyConnected {x : EuclideanSpace ℝ (Fin 4) | 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3} := by
  let S : Set (EuclideanSpace ℝ (Fin 4)) := {x | 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3}
  have hopen : IsOpen S :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).inter
      ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous).inter
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 3).continuous))
  have hconv : Convex ℝ S := fun x ⟨hx1, hx2, hx3⟩ y ⟨hy1, hy2, hy3⟩ a b ha hb hab ↦ by
    change 0 < a * x 1 + b * y 1 ∧ 0 < a * x 2 + b * y 2 ∧ 0 < a * x 3 + b * y 3
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp [show b = 1 by linarith, hy1, hy2, hy3]
    · exact ⟨add_pos_of_pos_of_nonneg (mul_pos ha' hx1) (mul_nonneg hb hy1.le),
        add_pos_of_pos_of_nonneg (mul_pos ha' hx2) (mul_nonneg hb hy2.le),
        add_pos_of_pos_of_nonneg (mul_pos ha' hx3) (mul_nonneg hb hy3.le)⟩
  have hcon : ContractibleSpace S :=
    hconv.contractibleSpace ⟨WithLp.toLp 2 ![0, 1, 1, 1], by simp [S]⟩
  exact ⟨hopen, SimplyConnectedSpace.ofContractible _⟩

private lemma harmonicMeridCharEq_counterexample {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ {y : EuclideanSpace ℝ (Fin 4) | 0 < y 1 ∧ 0 < y 2 ∧ 0 < y 3}) :
    let g : ℝ × ℝ → ℝ := fun p ↦ 3 * p.1 ^ 2 - p.2 ^ 2
    let h : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ 3 * y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2
    let V₀ : ℝ × ℝ → ℝ := fun p ↦ 6 * p.1; let Vρ : ℝ × ℝ → ℝ := fun p ↦ -2 * p.2
    let J := jacobianMatrix (gradient h) x; let p := (x 0, cylRho x)
    ContDiff ℝ ⊤ h ∧ (∀ y, h y = g (y 0, cylRho y)) ∧ Laplacian.laplacian h x = 0 ∧
      IsGASPEAt 0 g p ∧ IsHarmonicMeridFieldSysAt V₀ Vρ p ∧
      gradient h x = harmonicMeridField V₀ Vρ x ∧ J = harmonicMeridJacobian Vρ x ∧
      J = Matrix.diagonal ![6, -2, -2, -2] ∧ J.charpoly.IsRoot 6 ∧
      principalInvariant1 J = 0 ∧ principalInvariant2 J = -24 ∧
      principalInvariant3 J = 64 ∧ principalInvariant4 J = -48 ∧
      -(partialX0 Vρ p ^ 2 + partialRho Vρ p ^ 2) -
          (Vρ p / cylRho x) * partialRho Vρ p - (Vρ p / cylRho x) ^ 2 = -12 ∧
      -(Vρ p / cylRho x) * (partialX0 Vρ p ^ 2 + partialRho Vρ p ^ 2) -
          (Vρ p / cylRho x) ^ 2 * partialRho Vρ p = 16 ∧
      (6 : ℝ) ^ 3 + principalInvariant2 J * 6 - principalInvariant3 J +
          principalInvariant4 J * 6 ≠ 0 ∧
      (6 : ℝ) ^ 3 + (-12 : ℝ) * 6 - 16 + (-48 : ℝ) * 6 ≠ 0 := by
  dsimp only
  have hxρ : 0 < cylRho x := cylRho_pos_of_three_pos hx.2.2
  let g : ℝ × ℝ → ℝ := fun p ↦ 3 * p.1 ^ 2 - p.2 ^ 2
  let h : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ 3 * y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2
  let V₀ : ℝ × ℝ → ℝ := fun p ↦ 6 * p.1; let Vρ : ℝ × ℝ → ℝ := fun p ↦ -2 * p.2
  have hh_smooth : ContDiff ℝ ⊤ h := by
    let P (i : Fin 4) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff (n := ⊤)
    exact (((contDiff_const.mul ((P 0).pow 2)).sub ((P 1).pow 2)).sub ((P 2).pow 2)).sub
      ((P 3).pow 2)
  have hg_smooth : ContDiff ℝ ⊤ g := by dsimp [g]; fun_prop
  have h_eq_g (y : EuclideanSpace ℝ (Fin 4)) : h y = g (y 0, cylRho y) := by
    dsimp [h, g]; rw [cylRho_sq]; ring
  have hpx0_V₀ (q : ℝ × ℝ) : partialX0 V₀ q = 6 :=
    partialX0_of_hasDerivAt (((hasDerivAt_id q.1).const_mul (6 : ℝ)).congr_deriv (by ring))
  have hprho_V₀ (q : ℝ × ℝ) : partialRho V₀ q = 0 :=
    partialRho_of_hasDerivAt (hasDerivAt_const q.2 (6 * q.1))
  have hpx0_Vρ (q : ℝ × ℝ) : partialX0 Vρ q = 0 :=
    partialX0_of_hasDerivAt (hasDerivAt_const q.1 (-2 * q.2))
  have hprho_Vρ (q : ℝ × ℝ) : partialRho Vρ q = -2 :=
    partialRho_of_hasDerivAt (((hasDerivAt_id q.2).const_mul (-2 : ℝ)).congr_deriv (by ring))
  have hpx0_g : partialX0 g = V₀ := funext fun q ↦ partialX0_of_hasDerivAt
    ((((hasDerivAt_id q.1).pow 2).const_mul (3 : ℝ) |>.sub_const (q.2 ^ 2)).congr_deriv
      (by dsimp [V₀]; ring))
  have hprho_g : partialRho g = Vρ := funext fun q ↦ partialRho_of_hasDerivAt
    (((hasDerivAt_const q.2 (3 * q.1 ^ 2)).sub ((hasDerivAt_id q.2).pow 2)).congr_deriv
      (by dsimp [Vρ]; ring))
  have hsys : IsHarmonicMeridFieldSysAt V₀ Vρ (x 0, cylRho x) := by
    rw [isHarmonicMeridFieldSysAt_def, hpx0_V₀, hprho_V₀, hpx0_Vρ, hprho_Vρ]
    dsimp [Vρ]; exact ⟨by ring, rfl⟩
  have hg2 : ContDiffAt ℝ 2 g (x 0, cylRho x) := hg_smooth.contDiffAt.of_le le_top
  have hgaspe : IsGASPEAt 0 g (x 0, cylRho x) := by
    rw [isGASPEAt_zero_iff_isHarmonicMeridFieldSysAt hg2, hpx0_g, hprho_g]; exact hsys
  have hopen_ρ : IsOpen {y : EuclideanSpace ℝ (Fin 4) | 0 < cylRho y} :=
    isOpen_lt continuous_const (Real.continuous_sqrt.comp
      ((((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.pow 2)).add
        ((EuclideanSpace.proj (𝕜 := ℝ) 3).continuous.pow 2)))
  have hgrad_ev : gradient h =ᶠ[𝓝 x] harmonicMeridField V₀ Vρ := by
    filter_upwards [hopen_ρ.mem_nhds hxρ] with y hyρ
    rw [show h = fun z ↦ g (z 0, cylRho z) from funext h_eq_g,
      gradient_meridionalPotential_eq_harmonicMeridField hyρ
        (hg_smooth.contDiffAt.differentiableAt (by simp)), hpx0_g, hprho_g]
  have hjm : jacobianMatrix (gradient h) x = jacobianMatrix (harmonicMeridField V₀ Vρ) x := by
    ext l m
    have hl : (fun y ↦ gradient h y l) =ᶠ[𝓝 x] fun y ↦ harmonicMeridField V₀ Vρ y l :=
      hgrad_ev.mono fun y hy ↦ congrArg (fun v ↦ v l) hy
    rw [jacobianMatrix_def, jacobianMatrix_def, Matrix.of_apply, Matrix.of_apply,
      partialDeriv_def, partialDeriv_def, hl.fderiv_eq]
  have hV₀_d : DifferentiableAt ℝ V₀ (x 0, cylRho x) := by dsimp [V₀]; fun_prop
  have hVρ_d : DifferentiableAt ℝ Vρ (x 0, cylRho x) := by dsimp [Vρ]; fun_prop
  have hJ_merid := hjm.trans (jacobianMatrix_harmonicMeridField_eq hxρ hV₀_d hVρ_d hsys)
  have hq : Vρ (x 0, cylRho x) / cylRho x = -2 := by dsimp [Vρ]; field_simp [hxρ.ne']
  have hJ_diag : jacobianMatrix (gradient h) x = Matrix.diagonal ![6, -2, -2, -2] := by
    rw [hJ_merid]; ext l m
    rw [harmonicMeridJacobian_def, Matrix.of_apply, hpx0_Vρ, hprho_Vρ, hq]
    have hsq_ne : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≠ 0 := by rw [← cylRho_sq]; positivity
    rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
      simp only [Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.reduceEq, ↓reduceIte, zero_mul, cylRho_sq] <;>
      (field_simp [hxρ.ne', hsq_ne]; ring)
  have hroot6 : (jacobianMatrix (gradient h) x).charpoly.IsRoot 6 := by
    rw [hjm, harmonicMeridEigenvalue_charpoly_isRoot_iff hxρ hV₀_d hVρ_d hsys,
      hpx0_Vρ, hprho_Vρ, hq]
    right; left
    rw [show ((-2 : ℝ) + -2) ^ 2 + 0 ^ 2 = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hI2 : principalInvariant2 (jacobianMatrix (gradient h) x) = -24 := by
    rw [hJ_merid, principalInvariant2_harmonicMeridJacobian Vρ hxρ, hpx0_Vρ, hprho_Vρ, hq]; norm_num
  have hI3 : principalInvariant3 (jacobianMatrix (gradient h) x) = 64 := by
    rw [hJ_merid, principalInvariant3_harmonicMeridJacobian Vρ hxρ, hpx0_Vρ, hprho_Vρ, hq]; norm_num
  have hI4 : principalInvariant4 (jacobianMatrix (gradient h) x) = -48 := by
    rw [hJ_merid, principalInvariant4_harmonicMeridJacobian Vρ hxρ, hpx0_Vρ, hprho_Vρ, hq]; norm_num
  refine ⟨hh_smooth, h_eq_g, ?_, hgaspe, hsys, hgrad_ev.self_of_nhds, hJ_merid, hJ_diag, hroot6,
    by rw [hJ_merid, principalInvariant1_harmonicMeridJacobian Vρ hxρ], hI2, hI3, hI4,
    by rw [hpx0_Vρ, hprho_Vρ, hq]; norm_num, by rw [hpx0_Vρ, hprho_Vρ, hq]; norm_num,
    by rw [hI2, hI3, hI4]; norm_num, by norm_num⟩
  change Laplacian.laplacian h x = 0
  rw [show h = fun y ↦ g (y 0, cylRho y) from funext h_eq_g,
    laplacian_harmonicMeridPotential_eq_zero_iff hxρ hg2]; exact hgaspe

/-! ### 3. Four-Dimensional Harmonic Meridional Mappings of the First and Second Kind -/

/-- Four-dimensional harmonic meridional mapping of the first kind on $\Lambda$. -/
def IsHarmonicMeridMappingFirstKindOn
    (u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (Λ : Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  IsOpen Λ ∧ IsSimplyConnected Λ ∧ (∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0 ∧ x 3 ≠ 0) ∧
    ContDiffOn ℝ 1 u Λ ∧ (∀ x ∈ Λ, IsRieszSystemAt u x ∧ IsAxialSymmAt u x)

/-- Definitional unfolding of `IsHarmonicMeridMappingFirstKindOn`. -/
theorem isHarmonicMeridMappingFirstKindOn_def
    (u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (Λ : Set (EuclideanSpace ℝ (Fin 4))) :
    IsHarmonicMeridMappingFirstKindOn u Λ ↔
      IsOpen Λ ∧ IsSimplyConnected Λ ∧ (∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0 ∧ x 3 ≠ 0) ∧
        ContDiffOn ℝ 1 u Λ ∧ (∀ x ∈ Λ, IsRieszSystemAt u x ∧ IsAxialSymmAt u x) := Iff.rfl

/-- Four-dimensional harmonic meridional mapping of the second kind $V = \overline{u}$ on
$\Lambda$. -/
def IsHarmonicMeridMappingSecondKindOn
    (V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (Λ : Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  ∃ u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
    IsHarmonicMeridMappingFirstKindOn u Λ ∧ V = fun x ↦ quatConjVec (u x)

/-- Definitional unfolding of `IsHarmonicMeridMappingSecondKindOn`. -/
theorem isHarmonicMeridMappingSecondKindOn_def
    (V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (Λ : Set (EuclideanSpace ℝ (Fin 4))) :
    IsHarmonicMeridMappingSecondKindOn V Λ ↔
      ∃ u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
        IsHarmonicMeridMappingFirstKindOn u Λ ∧ V = fun x ↦ quatConjVec (u x) := Iff.rfl

@[simp] theorem isHarmonicMeridMappingSecondKindOn_quatConjVec_iff
    (u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (Λ : Set (EuclideanSpace ℝ (Fin 4))) :
    IsHarmonicMeridMappingSecondKindOn (fun x ↦ quatConjVec (u x)) Λ ↔
      IsHarmonicMeridMappingFirstKindOn u Λ := by
  rw [isHarmonicMeridMappingSecondKindOn_def]
  refine ⟨fun ⟨w, hw, heq⟩ ↦ ?_, fun hu ↦ ⟨u, hu, rfl⟩⟩
  exact (funext fun x ↦ by simpa using (congrArg quatConjVec (congrFun heq x)).symm : w = u) ▸ hw

private lemma contDiffOn_quatConjVec_comp {n : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {Λ : Set (EuclideanSpace ℝ (Fin 4))} (hf : ContDiffOn ℝ n f Λ) :
    ContDiffOn ℝ n (fun x ↦ quatConjVec (f x)) Λ := by
  let Lₗ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := quatConjVec
      map_add' := fun a b ↦ by
        ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [neg_add_rev, add_comm]
      map_smul' := fun c a ↦ by ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp }
  exact Lₗ.toContinuousLinearMap.contDiff.comp_contDiffOn hf

/-- Direct static-potential characterization of harmonic meridional mappings of the second kind. -/
theorem isHarmonicMeridMappingSecondKindOn_iff_static
    (V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (Λ : Set (EuclideanSpace ℝ (Fin 4))) :
    IsHarmonicMeridMappingSecondKindOn V Λ ↔
      IsOpen Λ ∧ IsSimplyConnected Λ ∧ (∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0 ∧ x 3 ≠ 0) ∧
        ContDiffOn ℝ 1 V Λ ∧
        (∀ x ∈ Λ, IsStaticPotentialFieldAt (fun _ ↦ 1) V x ∧ IsAxialSymmAt V x) := by
  conv_lhs => rw [show V = fun x ↦ quatConjVec (quatConjVec (V x)) from
    funext fun x ↦ (quatConjVec_involutive (V x)).symm]
  rw [isHarmonicMeridMappingSecondKindOn_quatConjVec_iff, isHarmonicMeridMappingFirstKindOn_def]
  constructor
  · rintro ⟨hopen, hsc, hcoords, hcu, hriesz⟩
    refine ⟨hopen, hsc, hcoords, by simpa using contDiffOn_quatConjVec_comp hcu, fun x hxΛ ↦ ?_⟩
    obtain ⟨hrx, hax⟩ := hriesz x hxΛ
    rw [isRieszSystemAt_iff_static
      ((hcu.contDiffAt (hopen.mem_nhds hxΛ)).differentiableAt one_ne_zero)] at hrx
    simpa [isAxialSymmAt_iff_quatConjVec] using And.intro hrx hax
  · rintro ⟨hopen, hsc, hcoords, hcV, hstat⟩
    refine ⟨hopen, hsc, hcoords, contDiffOn_quatConjVec_comp hcV, fun x hxΛ ↦ ?_⟩
    obtain ⟨hsx, hax⟩ := hstat x hxΛ
    rw [isRieszSystemAt_iff_static (((contDiffOn_quatConjVec_comp hcV).contDiffAt
      (hopen.mem_nhds hxΛ)).differentiableAt one_ne_zero), isAxialSymmAt_iff_quatConjVec]
    simpa using And.intro hsx hax

private lemma cylRho_pos_of_coords_ne_zero {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x 1 ≠ 0 ∧ x 2 ≠ 0 ∧ x 3 ≠ 0) : 0 < cylRho x :=
  Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_ne_zero hx.1, sq_nonneg (x 2), sq_nonneg (x 3)])

/-- Lift of a $C^1$ `IsHarmonicVekuaMeridAt` solution to a harmonic meridional mapping of the
first kind on $\Lambda$. -/
theorem isHarmonicMeridMappingFirstKindOn_of_vekua {u₀ uρ : ℝ × ℝ → ℝ}
    {Λ : Set (EuclideanSpace ℝ (Fin 4))} (hopen : IsOpen Λ) (hsc : IsSimplyConnected Λ)
    (hcoords : ∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0 ∧ x 3 ≠ 0)
    (hreg : ∀ x ∈ Λ, ContDiffAt ℝ 1 u₀ (x 0, cylRho x) ∧ ContDiffAt ℝ 1 uρ (x 0, cylRho x) ∧
      IsHarmonicVekuaMeridAt u₀ uρ (x 0, cylRho x)) :
    IsHarmonicMeridMappingFirstKindOn (harmonicMeridField u₀ uρ) Λ :=
  ⟨hopen, hsc, hcoords, fun x hxΛ ↦
    (contDiffAt_harmonicMeridField (cylRho_pos_of_coords_ne_zero (hcoords x hxΛ))
      (hreg x hxΛ).1 (hreg x hxΛ).2.1).contDiffWithinAt,
    fun x hxΛ ↦ ⟨(isRieszSystemAt_harmonicMeridField_iff
        (cylRho_pos_of_coords_ne_zero (hcoords x hxΛ))
        ((hreg x hxΛ).1.differentiableAt one_ne_zero)
        ((hreg x hxΛ).2.1.differentiableAt one_ne_zero)).mpr (hreg x hxΛ).2.2,
      isAxialSymmAt_harmonicMeridField u₀ uρ x⟩⟩

/-- Radial meridian slice of `V` along the meridian half-plane passing through `x`. -/
noncomputable def harmonicMeridRadialSlice
    (V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) (p : ℝ × ℝ) : ℝ :=
  let ρ₀ := cylRho x
  let e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  let y := p.1 • e₀ + (p.2 / ρ₀) • (x - x 0 • e₀)
  (x 1 * V y 1 + x 2 * V y 2 + x 3 * V y 3) / ρ₀

/-- Definitional unfolding of `harmonicMeridRadialSlice`. -/
theorem harmonicMeridRadialSlice_def (V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) (p : ℝ × ℝ) :
    harmonicMeridRadialSlice V x p =
      let ρ₀ := cylRho x
      let e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
      let y := p.1 • e₀ + (p.2 / ρ₀) • (x - x 0 • e₀)
      (x 1 * V y 1 + x 2 * V y 2 + x 3 * V y 3) / ρ₀ := rfl

private lemma radialSlice_partials_of_axial
    {V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {q : EuclideanSpace ℝ (Fin 4) → ℝ} {Λ : Set (EuclideanSpace ℝ (Fin 4))}
    {x : EuclideanSpace ℝ (Fin 4)} {γ : ℝ} (hopen : IsOpen Λ) (hxΛ : x ∈ Λ)
    (hxρ : 0 < cylRho x) (hdq : DifferentiableAt ℝ q x)
    (hVq_on : ∀ y ∈ Λ, ∀ {l : Fin 4}, l ≠ 0 → V y l = q y * y l)
    (hγ1 : partialDeriv q 1 x = γ * x 1) (hγ2 : partialDeriv q 2 x = γ * x 2)
    (hγ3 : partialDeriv q 3 x = γ * x 3) :
    harmonicMeridRadialSlice V x (x 0, cylRho x) / cylRho x = q x ∧
      partialX0 (harmonicMeridRadialSlice V x) (x 0, cylRho x) =
        cylRho x * partialDeriv q 0 x ∧
      partialRho (harmonicMeridRadialSlice V x) (x 0, cylRho x) = q x + γ * cylRho x ^ 2 := by
  set ρ₀ := cylRho x
  have hρ₀ : ρ₀ ≠ 0 := hxρ.ne'
  let e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  let x_sp : EuclideanSpace ℝ (Fin 4) := x - x 0 • e₀
  let σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun p ↦ p.1 • e₀ + (p.2 / ρ₀) • x_sp
  have hσ_at : σ (x 0, ρ₀) = x := by simp [σ, x_sp, div_self hρ₀]
  have hσ_cont : Continuous σ :=
    (continuous_fst.smul continuous_const).add
      ((continuous_snd.div_const ρ₀).smul continuous_const)
  have hev_slice : harmonicMeridRadialSlice V x =ᶠ[𝓝 (x 0, ρ₀)] fun p ↦ p.2 * q (σ p) := by
    filter_upwards [hσ_cont.continuousAt.tendsto (hσ_at ▸ hopen.mem_nhds hxΛ)] with p hpΛ
    change (x 1 * V (σ p) 1 + x 2 * V (σ p) 2 + x 3 * V (σ p) 3) / ρ₀ = p.2 * q (σ p)
    rw [hVq_on (σ p) hpΛ (by decide), hVq_on (σ p) hpΛ (by decide), hVq_on (σ p) hpΛ (by decide)]
    have hc (m : Fin 4) (hm : m ≠ 0) : σ p m = p.2 / ρ₀ * x m := by
      rcases fin4_cases m with rfl | rfl | rfl | rfl <;> [exact absurd rfl hm; simp [σ, x_sp, e₀];
        simp [σ, x_sp, e₀]; simp [σ, x_sp, e₀]]
    rw [hc 1 (by decide), hc 2 (by decide), hc 3 (by decide)]
    field_simp [hρ₀]; linear_combination p.2 * q (σ p) * (cylRho_sq x).symm
  have hdq_σ : HasFDerivAt q (fderiv ℝ q x) (σ (x 0, ρ₀)) := by rw [hσ_at]; exact hdq.hasFDerivAt
  have hev_t : (fun t ↦ harmonicMeridRadialSlice V x (t, ρ₀)) =ᶠ[𝓝 (x 0)]
      fun t ↦ ρ₀ * q (σ (t, ρ₀)) :=
    (by fun_prop : ContinuousAt (fun t : ℝ ↦ (t, ρ₀)) (x 0)).eventually hev_slice
  have hdt : HasDerivAt (fun t : ℝ ↦ σ (t, ρ₀)) e₀ (x 0) :=
    (((hasDerivAt_id (x 0)).smul_const e₀).add_const ((ρ₀ / ρ₀) • x_sp)).congr_deriv (by simp)
  have hev_r : (fun r ↦ harmonicMeridRadialSlice V x (x 0, r)) =ᶠ[𝓝 ρ₀]
      fun r ↦ r * q (σ (x 0, r)) :=
    (by fun_prop : ContinuousAt (fun r : ℝ ↦ (x 0, r)) ρ₀).eventually hev_slice
  have hdr : HasDerivAt (fun r : ℝ ↦ σ (x 0, r)) (ρ₀⁻¹ • x_sp) ρ₀ :=
    ((hasDerivAt_const ρ₀ (x 0 • e₀)).add
      (((hasDerivAt_id ρ₀).div_const ρ₀).smul_const x_sp)).congr_deriv
      (by simp [one_div])
  have hd_q : HasDerivAt (fun r : ℝ ↦ q (σ (x 0, r))) (γ * ρ₀) ρ₀ := by
    refine (hdq_σ.comp_hasDerivAt ρ₀ hdr).congr_deriv ?_
    have hsp : x_sp = x 1 • EuclideanSpace.single 1 1 + x 2 • EuclideanSpace.single 2 1 +
        x 3 • EuclideanSpace.single 3 1 := by
      ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [x_sp, e₀]
    rw [hsp, map_smul, map_add, map_add, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul, ← partialDeriv_def, hγ1, hγ2, hγ3]
    field_simp [hρ₀]; linear_combination γ * (cylRho_sq x).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hev_slice.self_of_nhds]; dsimp only; rw [hσ_at, mul_div_cancel_left₀ _ hρ₀]
  · rw [partialX0_def, hev_t.deriv_eq]
    exact (((hdq_σ.comp_hasDerivAt (x 0) hdt).congr_deriv rfl).const_mul ρ₀).deriv
  · rw [partialRho_def, hev_r.deriv_eq]
    exact (((hasDerivAt_id' ρ₀).mul hd_q).congr_deriv (by rw [hσ_at]; ring)).deriv

/-- At every point `x ∈ Λ` of any harmonic meridional mapping of the second kind `V` on `Λ`,
`jacobianMatrix V x` equals `harmonicMeridJacobian (harmonicMeridRadialSlice V x) x`. -/
theorem jacobianMatrix_eq_harmonicMeridJacobian_of_secondKind
    {V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {Λ : Set (EuclideanSpace ℝ (Fin 4))} (hV : IsHarmonicMeridMappingSecondKindOn V Λ)
    {x : EuclideanSpace ℝ (Fin 4)} (hxΛ : x ∈ Λ) :
    jacobianMatrix V x = harmonicMeridJacobian (harmonicMeridRadialSlice V x) x := by
  obtain ⟨hopen, _, hcoords, hcV, hstat⟩ :=
    (isHarmonicMeridMappingSecondKindOn_iff_static V Λ).mp hV
  have hx_ne := hcoords x hxΛ
  have hxρ : 0 < cylRho x := cylRho_pos_of_coords_ne_zero hx_ne
  have hdV := (hcV.contDiffAt (hopen.mem_nhds hxΛ)).differentiableAt one_ne_zero
  let q : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦
    (y 1 * V y 1 + y 2 * V y 2 + y 3 * V y 3) * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)⁻¹
  have hsq_pos : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≠ 0 := by rw [← cylRho_sq]; exact pow_ne_zero 2 hxρ.ne'
  have hdVi (i : Fin 4) := (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hdV
  have hdq : DifferentiableAt ℝ q x :=
    ((((hasFDerivAt_coord 1 x).differentiableAt.mul (hdVi 1)).add
      ((hasFDerivAt_coord 2 x).differentiableAt.mul (hdVi 2))).add
      ((hasFDerivAt_coord 3 x).differentiableAt.mul (hdVi 3))).mul
      (((((hasFDerivAt_coord 1 x).pow 2).add ((hasFDerivAt_coord 2 x).pow 2)).add
        ((hasFDerivAt_coord 3 x).pow 2)).differentiableAt.inv hsq_pos)
  have hVq_on : ∀ y ∈ Λ, ∀ {l : Fin 4}, l ≠ 0 → V y l = q y * y l := fun y hy l hl ↦ by
    obtain ⟨h12, h13, h23⟩ := (hstat y hy).2
    have hysq : y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 ≠ 0 := by
      rw [← cylRho_sq]; exact pow_ne_zero 2 (cylRho_pos_of_coords_ne_zero (hcoords y hy)).ne'
    dsimp [q]; field_simp [hysq]
    rcases fin4_cases l with rfl | rfl | rfl | rfl
    · exact absurd rfl hl
    · linear_combination y 2 * h12 + y 3 * h13
    · linear_combination -y 1 * h12 + y 3 * h23
    · linear_combination -y 1 * h13 - y 2 * h23
  have hd_pos : ∀ {l : Fin 4}, l ≠ 0 → ∀ m : Fin 4,
      partialDeriv (fun y ↦ V y l) m x =
        partialDeriv q m x * x l + q x * (if l = m then 1 else 0) := fun {l} hl m ↦ by
    have hev : (fun y ↦ V y l) =ᶠ[𝓝 x] fun y ↦ q y * y l := by
      filter_upwards [hopen.mem_nhds hxΛ] with y hy using hVq_on y hy hl
    rw [partialDeriv_def, hev.fderiv_eq, ← partialDeriv_def,
      partialDeriv_mul hdq (hasFDerivAt_coord l x).differentiableAt m,
      partialDeriv_of_hasFDerivAt (hasFDerivAt_coord l x) m]
    rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases m with rfl | rfl | rfl | rfl <;> simp
  obtain ⟨hdiv0, hcurl⟩ := (hstat x hxΛ).1
  rw [show (fun y ↦ (1 : ℝ) • V y) = V from funext fun y ↦ one_smul ℝ (V y)] at hdiv0
  have hcurl_q : ∀ {l m : Fin 4}, l ≠ 0 → m ≠ 0 → l ≠ m →
      partialDeriv q m x * x l = partialDeriv q l x * x m := fun {l m} hl hm hlm ↦ by
    have hc := hcurl l m; rw [hd_pos hl m, hd_pos hm l] at hc; simpa [hlm, Ne.symm hlm] using hc
  set γ : ℝ := partialDeriv q 1 x / x 1
  have hγ1 : partialDeriv q 1 x = γ * x 1 := by dsimp [γ]; field_simp [hx_ne.1]
  have hγ2 : partialDeriv q 2 x = γ * x 2 := mul_right_cancel₀ hx_ne.1 (by
    have hc := hcurl_q (by decide : (1 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 0) (by decide)
    rw [hγ1] at hc; linear_combination hc)
  have hγ3 : partialDeriv q 3 x = γ * x 3 := mul_right_cancel₀ hx_ne.1 (by
    have hc := hcurl_q (by decide : (1 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 0) (by decide)
    rw [hγ1] at hc; linear_combination hc)
  have hd_0m : ∀ {m : Fin 4}, m ≠ 0 →
      partialDeriv (fun y ↦ V y 0) m x = partialDeriv q 0 x * x m := fun {m} hm ↦ by
    rw [hcurl 0 m, hd_pos hm 0]; simp [hm]
  have hd_00 : partialDeriv (fun y ↦ V y 0) 0 x = -(3 * q x + γ * cylRho x ^ 2) := by
    rw [divergence_def, Fin.sum_univ_four,
      hd_pos (by decide) 1, hd_pos (by decide) 2, hd_pos (by decide) 3, hγ1, hγ2, hγ3] at hdiv0
    simp only [↓reduceIte] at hdiv0; rw [cylRho_sq]; linarith
  obtain ⟨hv_val, hdx0_slice, hdrho_slice⟩ :=
    radialSlice_partials_of_axial hopen hxΛ hxρ hdq hVq_on hγ1 hγ2 hγ3
  ext l m
  rw [jacobianMatrix_def, Matrix.of_apply, harmonicMeridJacobian_def, Matrix.of_apply,
    hv_val, hdx0_slice, hdrho_slice]
  by_cases hl : l = 0
  · subst hl
    by_cases hm : m = 0
    · subst hm; simp only [↓reduceIte]; rw [hd_00]; ring
    · simp only [↓reduceIte, hm]; rw [hd_0m hm]; field_simp [hxρ.ne']
  · by_cases hm : m = 0
    · subst hm; simp only [hl, ↓reduceIte]; rw [hd_pos hl 0]
      simp only [hl, ↓reduceIte, mul_zero, add_zero]; field_simp [hxρ.ne']
    · rw [hd_pos hl m]
      rcases fin4_cases l with rfl | rfl | rfl | rfl
      · exact absurd rfl hl
      all_goals
        rcases fin4_cases m with rfl | rfl | rfl | rfl
        · exact absurd rfl hm
        all_goals
          simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero,
            cylRho_sq, hγ1, hγ2, hγ3]
          field_simp [hxρ.ne', hsq_pos]; ring

/-- Coincidence of the degenerate set of every harmonic meridional mapping of the second kind `V`
on `Λ` with the zero-determinant set of `harmonicMeridJacobian`. -/
theorem degenerateSet_eq_harmonicMeridJacobian_of_secondKind
    {V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {Λ : Set (EuclideanSpace ℝ (Fin 4))} (hV : IsHarmonicMeridMappingSecondKindOn V Λ) :
    degenerateSet V Λ =
      {x ∈ Λ | (harmonicMeridJacobian (harmonicMeridRadialSlice V x) x).det = 0} := by
  ext x; change (x ∈ Λ ∧ (jacobianMatrix V x).det = 0) ↔ _
  exact and_congr_right fun hxΛ ↦ by
    rw [jacobianMatrix_eq_harmonicMeridJacobian_of_secondKind hV hxΛ]

/-- For a meridional lift `harmonicMeridField V₀ Vρ` satisfying `IsHarmonicMeridFieldSysAt` on
$\Lambda \subseteq \{\rho > 0\}$, `degenerateSet` coincides with the zero-determinant set of
`harmonicMeridJacobian Vρ` and with the explicit two-equation locus. -/
theorem degenerateSet_harmonicMeridField_eq {V₀ Vρ : ℝ × ℝ → ℝ}
    {Λ : Set (EuclideanSpace ℝ (Fin 4))}
    (hΛ : ∀ x ∈ Λ, 0 < cylRho x ∧ DifferentiableAt ℝ V₀ (x 0, cylRho x) ∧
      DifferentiableAt ℝ Vρ (x 0, cylRho x) ∧ IsHarmonicMeridFieldSysAt V₀ Vρ (x 0, cylRho x)) :
    degenerateSet (harmonicMeridField V₀ Vρ) Λ =
        {x ∈ Λ | (harmonicMeridJacobian Vρ x).det = 0} ∧
      degenerateSet (harmonicMeridField V₀ Vρ) Λ =
        {x ∈ Λ | Vρ (x 0, cylRho x) = 0 ∨
          partialX0 Vρ (x 0, cylRho x) ^ 2 + partialRho Vρ (x 0, cylRho x) ^ 2 +
            2 * (Vρ (x 0, cylRho x) / cylRho x) * partialRho Vρ (x 0, cylRho x) = 0} := by
  refine ⟨?_, ?_⟩ <;> ext x <;>
    change (x ∈ Λ ∧ IsDegeneratePoint (harmonicMeridField V₀ Vρ) x) ↔ _ <;>
    refine and_congr_right fun hxΛ ↦ ?_
  · obtain ⟨hxρ, hV₀, hVρ, hsys⟩ := hΛ x hxΛ
    change (jacobianMatrix _ x).det = 0 ↔ _
    rw [jacobianMatrix_harmonicMeridField_eq hxρ hV₀ hVρ hsys]
  · obtain ⟨hxρ, hV₀, hVρ, hsys⟩ := hΛ x hxΛ
    exact isDegeneratePoint_harmonicMeridField_iff hxρ hV₀ hVρ hsys

/-- Concrete instantiation of `IsHarmonicMeridMappingFirstKindOn` on the positive octant via
$u(x) = (6 x_0, 2 x_1, 2 x_2, 2 x_3)$. -/
theorem isHarmonicMeridMappingFirstKindOn_quadric_octant :
    IsHarmonicMeridMappingFirstKindOn
      (harmonicMeridField (fun p ↦ 6 * p.1) (fun p ↦ 2 * p.2))
      {x : EuclideanSpace ℝ (Fin 4) | 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3} := by
  obtain ⟨hopen, hsc⟩ := isOpen_and_isSimplyConnected_harmonicMeridOctant
  refine isHarmonicMeridMappingFirstKindOn_of_vekua hopen hsc
    (fun x hx ↦ ⟨hx.1.ne', hx.2.1.ne', hx.2.2.ne'⟩) (fun x _ ↦ ⟨by fun_prop, by fun_prop, ?_⟩)
  have hd1 : partialX0 (fun p : ℝ × ℝ ↦ 6 * p.1) (x 0, cylRho x) = 6 :=
    partialX0_of_hasDerivAt (((hasDerivAt_id (x 0)).const_mul (6 : ℝ)).congr_deriv (by ring))
  have hd2 : partialRho (fun p : ℝ × ℝ ↦ 6 * p.1) (x 0, cylRho x) = 0 :=
    partialRho_of_hasDerivAt (hasDerivAt_const (cylRho x) (6 * x 0))
  have hd3 : partialX0 (fun p : ℝ × ℝ ↦ 2 * p.2) (x 0, cylRho x) = 0 :=
    partialX0_of_hasDerivAt (hasDerivAt_const (x 0) (2 * cylRho x))
  have hd4 : partialRho (fun p : ℝ × ℝ ↦ 2 * p.2) (x 0, cylRho x) = 2 :=
    partialRho_of_hasDerivAt (((hasDerivAt_id (cylRho x)).const_mul (2 : ℝ)).congr_deriv (by ring))
  rw [isHarmonicVekuaMeridAt_def, hd1, hd2, hd3, hd4]; exact ⟨by ring, by ring⟩

/-- Concrete instantiation of `IsHarmonicMeridMappingSecondKindOn` on the positive octant via
$V(x) = (6 x_0, -2 x_1, -2 x_2, -2 x_3)$. -/
theorem isHarmonicMeridMappingSecondKindOn_quadric_octant :
    IsHarmonicMeridMappingSecondKindOn
      (harmonicMeridField (fun p ↦ 6 * p.1) (fun p ↦ -2 * p.2))
      {x : EuclideanSpace ℝ (Fin 4) | 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3} := by
  rw [show harmonicMeridField (fun p ↦ 6 * p.1) (fun p ↦ -2 * p.2) =
      fun x ↦ quatConjVec (harmonicMeridField (fun p ↦ 6 * p.1) (fun p ↦ 2 * p.2) x) from by
    funext x; rw [quatConjVec_harmonicMeridField]; congr 1; funext q; ring,
    isHarmonicMeridMappingSecondKindOn_quatConjVec_iff]
  exact isHarmonicMeridMappingFirstKindOn_quadric_octant

/-! ### 4. Bessel $J_{-1/2}$ Harmonic Meridional Potential Model -/

private noncomputable def besselA (β ρ : ℝ) : ℝ :=
  β * deriv (Real.besselJ (-1 / 2)) (β * ρ) - 1 / (2 * ρ) * Real.besselJ (-1 / 2) (β * ρ)

private noncomputable def besselB (β ρ : ℝ) : ℝ :=
  β ^ 2 * deriv (deriv (Real.besselJ (-1 / 2))) (β * ρ) +
    1 / (4 * ρ ^ 2) * Real.besselJ (-1 / 2) (β * ρ)

/-- Harmonic ($\alpha = 0$) GASPE potential $g(x_0, \rho) = e^{\beta x_0} \rho^{-1/2}
J_{-1/2}(\beta \rho)$. -/
noncomputable def besselNegHalfPotential (β : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (β * p.1) * p.2 ^ (-1 / 2 : ℝ) * Real.besselJ (-1 / 2) (β * p.2)

/-- Definitional unfolding of `besselNegHalfPotential`. -/
theorem besselNegHalfPotential_def (β : ℝ) (p : ℝ × ℝ) :
    besselNegHalfPotential β p =
      Real.exp (β * p.1) * p.2 ^ (-1 / 2 : ℝ) * Real.besselJ (-1 / 2) (β * p.2) := rfl

/-- Longitudinal meridional component $V_0(x_0, \rho) = \beta e^{\beta x_0} \rho^{-1/2}
J_{-1/2}(\beta \rho)$. -/
noncomputable def besselNegHalfV0 (β : ℝ) (p : ℝ × ℝ) : ℝ :=
  β * Real.exp (β * p.1) * p.2 ^ (-1 / 2 : ℝ) * Real.besselJ (-1 / 2) (β * p.2)

/-- Definitional unfolding of `besselNegHalfV0`. -/
theorem besselNegHalfV0_def (β : ℝ) (p : ℝ × ℝ) :
    besselNegHalfV0 β p =
      β * Real.exp (β * p.1) * p.2 ^ (-1 / 2 : ℝ) * Real.besselJ (-1 / 2) (β * p.2) := rfl

/-- Radial meridional component $V_\rho(x_0, \rho) = e^{\beta x_0} \rho^{-1/2}
(\beta J'_{-1/2}(\beta \rho) - \frac{1}{2\rho} J_{-1/2}(\beta \rho))$. -/
noncomputable def besselNegHalfVRho (β : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (β * p.1) * p.2 ^ (-1 / 2 : ℝ) *
    (β * deriv (Real.besselJ (-1 / 2)) (β * p.2) -
      1 / (2 * p.2) * Real.besselJ (-1 / 2) (β * p.2))

/-- Definitional unfolding of `besselNegHalfVRho`. -/
theorem besselNegHalfVRho_def (β : ℝ) (p : ℝ × ℝ) :
    besselNegHalfVRho β p =
      Real.exp (β * p.1) * p.2 ^ (-1 / 2 : ℝ) *
        (β * deriv (Real.besselJ (-1 / 2)) (β * p.2) -
          1 / (2 * p.2) * Real.besselJ (-1 / 2) (β * p.2)) := rfl

/-- Four-dimensional scalar potential $h(x) = g(x_0, \rho(x))$ of the Bessel $J_{-1/2}$ model. -/
noncomputable def besselNegHalfScalarPotential (β : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  besselNegHalfPotential β (x 0, cylRho x)

/-- Definitional unfolding of `besselNegHalfScalarPotential`. -/
theorem besselNegHalfScalarPotential_def (β : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    besselNegHalfScalarPotential β x = besselNegHalfPotential β (x 0, cylRho x) := rfl

/-- Four-dimensional harmonic potential meridional vector field of the Bessel $J_{-1/2}$ model. -/
noncomputable def besselNegHalfField (β : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  harmonicMeridField (besselNegHalfV0 β) (besselNegHalfVRho β) x

/-- Definitional unfolding of `besselNegHalfField`. -/
theorem besselNegHalfField_def (β : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    besselNegHalfField β x = harmonicMeridField (besselNegHalfV0 β) (besselNegHalfVRho β) x := rfl

private lemma besselNegHalfPotential_eq_separated (β : ℝ) :
    besselNegHalfPotential β = fun q : ℝ × ℝ ↦
      (1 * Real.cosh (β * q.1) + 1 * Real.sinh (β * q.1)) *
        (q.2 ^ ((0 - 1 : ℝ) / 2) * (1 * Real.besselJ ((0 - 1 : ℝ) / 2) (β * q.2) +
          0 * (Complex.besselY (((0 - 1 : ℝ) / 2 : ℝ) : ℂ) ((β * q.2 : ℝ) : ℂ)).re)) := by
  funext q; rw [besselNegHalfPotential_def, (sep_ode_cosh_sinh β 1 1 q.1).2.2,
    show (0 - 1 : ℝ) / 2 = -1 / 2 by ring]; ring

/-- For `0 < β` and `0 < ρ`, `besselNegHalfPotential β` is $C^2$ at `(x₀, ρ)`. -/
theorem contDiffAt_besselNegHalfPotential {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (x₀ : ℝ) :
    ContDiffAt ℝ 2 (besselNegHalfPotential β) (x₀, ρ) := by
  rw [besselNegHalfPotential_eq_separated β]; exact contDiffAt_separated_bessel hρ hβ 0 1 0 1 1 x₀

/-- For `0 < β` and `0 < ρ`, `besselNegHalfPotential β` satisfies `IsGASPEAt 0` at `(x₀, ρ)`. -/
theorem isGASPEAt_zero_besselNegHalfPotential {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (x₀ : ℝ) :
    IsGASPEAt 0 (besselNegHalfPotential β) (x₀, ρ) := by
  rw [besselNegHalfPotential_eq_separated β]; exact isGASPEAt_separated_bessel hρ hβ 0 1 0 1 1 x₀

/-- For `0 < β` and `0 < cylRho x`, `besselNegHalfScalarPotential β` is harmonic at `x`. -/
theorem laplacian_besselNegHalfScalarPotential {β : ℝ} (hβ : 0 < β)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    Laplacian.laplacian (besselNegHalfScalarPotential β) x = 0 := by
  rw [show besselNegHalfScalarPotential β = fun y ↦ besselNegHalfPotential β (y 0, cylRho y) from
    rfl, laplacian_harmonicMeridPotential_eq_zero_iff hx
    (contDiffAt_besselNegHalfPotential hβ hx (x 0))]
  exact isGASPEAt_zero_besselNegHalfPotential hβ hx (x 0)

/-- Longitudinal partial derivative $\partial_{x_0} g(x_0, \rho) = V_0(x_0, \rho)$. -/
theorem partialX0_besselNegHalfPotential (β x₀ ρ : ℝ) :
    partialX0 (besselNegHalfPotential β) (x₀, ρ) = besselNegHalfV0 β (x₀, ρ) := by
  apply partialX0_of_hasDerivAt
  have hexp := (Real.hasDerivAt_exp (β * x₀)).comp x₀
    (by simpa [one_mul] using (hasDerivAt_id x₀).const_mul β)
  exact ((hexp.mul_const (ρ ^ (-1 / 2 : ℝ))).mul_const
    (Real.besselJ (-1 / 2) (β * ρ))).congr_deriv (by rw [besselNegHalfV0_def]; ring)

/-- Exact radial partial derivative $\partial_\rho g(x_0, \rho) = V_\rho(x_0, \rho)$ (`0 < β`,
`0 < ρ`). -/
theorem partialRho_besselNegHalfPotential {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (x₀ : ℝ) :
    partialRho (besselNegHalfPotential β) (x₀, ρ) = besselNegHalfVRho β (x₀, ρ) := by
  apply partialRho_of_hasDerivAt
  have hp : HasDerivAt (fun r : ℝ ↦ r ^ (-1 / 2 : ℝ))
      ((-1 / 2 : ℝ) * ρ ^ (-1 / 2 - 1 : ℝ)) ρ := by
    simpa using Real.hasDerivAt_rpow_const (x := ρ) (p := -1 / 2) (Or.inl hρ.ne')
  have hJ : HasDerivAt (fun r ↦ Real.besselJ (-1 / 2) (β * r))
      (deriv (Real.besselJ (-1 / 2)) (β * ρ) * β) ρ :=
    (Real.hasDerivAt_besselJ (-1 / 2) (mul_pos hβ hρ)).differentiableAt.hasDerivAt.comp ρ
      (by simpa [one_mul] using (hasDerivAt_id ρ).const_mul β)
  rw [show (fun r ↦ besselNegHalfPotential β (x₀, r)) = fun r ↦ Real.exp (β * x₀) *
      (r ^ (-1 / 2 : ℝ) * Real.besselJ (-1 / 2) (β * r)) from
    funext fun r ↦ by rw [besselNegHalfPotential_def]; ring]
  refine ((hp.mul hJ).const_mul (Real.exp (β * x₀))).congr_deriv ?_
  rw [Real.rpow_sub hρ, Real.rpow_one, besselNegHalfVRho_def]; field_simp [hρ.ne']; ring

private lemma contDiffAt_besselNegHalfV0 {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (x₀ : ℝ) :
    ContDiffAt ℝ 1 (besselNegHalfV0 β) (x₀, ρ) := by
  rw [show besselNegHalfV0 β = partialX0 (besselNegHalfPotential β) from
    funext fun q ↦ (partialX0_besselNegHalfPotential β q.1 q.2).symm]
  exact contDiffAt_partialX0 (contDiffAt_besselNegHalfPotential hβ hρ x₀)

private lemma contDiffAt_besselNegHalfVRho {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (x₀ : ℝ) :
    ContDiffAt ℝ 1 (besselNegHalfVRho β) (x₀, ρ) := by
  have hev : besselNegHalfVRho β =ᶠ[𝓝 (x₀, ρ)] partialRho (besselNegHalfPotential β) := by
    filter_upwards [(continuous_snd.tendsto (x₀, ρ)).eventually (eventually_gt_nhds hρ)]
      with q hqpos using (partialRho_besselNegHalfPotential hβ hqpos q.1).symm
  exact (contDiffAt_partialRho (contDiffAt_besselNegHalfPotential hβ hρ x₀)).congr_of_eventuallyEq
    hev

/-- Outside the $x_0$-axis (`0 < cylRho x`), `gradient (besselNegHalfScalarPotential β) x` equals
`besselNegHalfField β x` for `0 < β`. -/
theorem gradient_besselNegHalfScalarPotential {β : ℝ} (hβ : 0 < β)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    gradient (besselNegHalfScalarPotential β) x = besselNegHalfField β x := by
  rw [show besselNegHalfScalarPotential β = fun y ↦ besselNegHalfPotential β (y 0, cylRho y) from
    rfl, gradient_meridionalPotential_eq_harmonicMeridField hx
    ((contDiffAt_besselNegHalfPotential hβ hx (x 0)).differentiableAt two_ne_zero),
    besselNegHalfField_def]
  ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    simp [partialX0_besselNegHalfPotential, partialRho_besselNegHalfPotential hβ hx]

/-- Longitudinal partial derivative of `besselNegHalfVRho β`. -/
theorem partialX0_besselNegHalfVRho (β x₀ ρ : ℝ) :
    partialX0 (besselNegHalfVRho β) (x₀, ρ) =
      β * Real.exp (β * x₀) * ρ ^ (-1 / 2 : ℝ) *
        (β * deriv (Real.besselJ (-1 / 2)) (β * ρ) -
          1 / (2 * ρ) * Real.besselJ (-1 / 2) (β * ρ)) := by
  apply partialX0_of_hasDerivAt
  have hexp := (Real.hasDerivAt_exp (β * x₀)).comp x₀
    (by simpa [one_mul] using (hasDerivAt_id x₀).const_mul β)
  set C := ρ ^ (-1 / 2 : ℝ) * besselA β ρ
  rw [show (fun t ↦ besselNegHalfVRho β (t, ρ)) = fun t ↦ Real.exp (β * t) * C from
    funext fun t ↦ by rw [besselNegHalfVRho_def]; dsimp [C, besselA]; ring]
  exact (hexp.mul_const C).congr_deriv (by dsimp [C, besselA]; ring)

/-- Radial partial derivative of `besselNegHalfVRho β` for `0 < β` and `0 < ρ`. -/
theorem partialRho_besselNegHalfVRho {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (x₀ : ℝ) :
    partialRho (besselNegHalfVRho β) (x₀, ρ) =
      Real.exp (β * x₀) * ρ ^ (-1 / 2 : ℝ) *
        (β ^ 2 * deriv (deriv (Real.besselJ (-1 / 2))) (β * ρ) -
          β / ρ * deriv (Real.besselJ (-1 / 2)) (β * ρ) +
          3 / (4 * ρ ^ 2) * Real.besselJ (-1 / 2) (β * ρ)) := by
  apply partialRho_of_hasDerivAt
  have hbρ : 0 < β * ρ := mul_pos hβ hρ
  have hlin : HasDerivAt (fun r : ℝ ↦ β * r) β ρ := by
    simpa [one_mul] using (hasDerivAt_id ρ).const_mul β
  have hp : HasDerivAt (fun r : ℝ ↦ r ^ (-1 / 2 : ℝ))
      ((-1 / 2 : ℝ) * ρ ^ (-1 / 2 - 1 : ℝ)) ρ := by
    simpa using Real.hasDerivAt_rpow_const (x := ρ) (p := -1 / 2) (Or.inl hρ.ne')
  have hevJ' : deriv (Real.besselJ (-1 / 2)) =ᶠ[𝓝 (β * ρ)]
      fun t ↦ (Real.besselJ (-1 / 2 - 1) t - Real.besselJ (-1 / 2 + 1) t) / 2 := by
    filter_upwards [eventually_gt_nhds hbρ] with t ht
    exact Real.deriv_besselJ_eq_sub_div (-1 / 2) ht
  have hdJ'_at := ((((Real.hasDerivAt_besselJ_div (-1 / 2 - 1) hbρ).sub
    (Real.hasDerivAt_besselJ_div (-1 / 2 + 1) hbρ)).div_const 2).congr_of_eventuallyEq
    hevJ').differentiableAt
  have hinv : HasDerivAt (fun r : ℝ ↦ 1 / (2 * r)) (-1 / (2 * ρ ^ 2)) ρ := by
    rw [show (fun r : ℝ ↦ 1 / (2 * r)) = fun r ↦ (1 / 2 : ℝ) * r⁻¹ from funext fun _ ↦ by ring]
    exact ((hasDerivAt_inv hρ.ne').const_mul (1 / 2 : ℝ)).congr_deriv (by field_simp [hρ.ne'])
  have hdJ0 := (Real.hasDerivAt_besselJ (-1 / 2) hbρ).differentiableAt.hasDerivAt.comp ρ hlin
  have htot : HasDerivAt (fun r ↦ besselNegHalfVRho β (x₀, r)) _ ρ :=
    ((hp.mul (((hdJ'_at.hasDerivAt.comp ρ hlin).const_mul β).sub (hinv.mul hdJ0))).const_mul
      (Real.exp (β * x₀))).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
        dsimp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply]
        rw [besselNegHalfVRho_def]; ring)
  refine htot.congr_deriv ?_
  dsimp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
  rw [Real.rpow_sub hρ, Real.rpow_one]; field_simp [hρ.ne']; ring

/-- For `0 < β` and `0 < ρ`, `(besselNegHalfV0 β, besselNegHalfVRho β)` satisfies
`IsHarmonicMeridFieldSysAt` at `(x₀, ρ)`. -/
theorem isHarmonicMeridFieldSysAt_besselNegHalf {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (x₀ : ℝ) :
    IsHarmonicMeridFieldSysAt (besselNegHalfV0 β) (besselNegHalfVRho β) (x₀, ρ) := by
  have heq0 : besselNegHalfV0 β = partialX0 (besselNegHalfPotential β) :=
    funext fun q ↦ (partialX0_besselNegHalfPotential β q.1 q.2).symm
  have hevρ : besselNegHalfVRho β =ᶠ[𝓝 (x₀, ρ)] partialRho (besselNegHalfPotential β) := by
    filter_upwards [(continuous_snd.tendsto (x₀, ρ)).eventually (eventually_gt_nhds hρ)]
      with q hqpos using (partialRho_besselNegHalfPotential hβ hqpos q.1).symm
  have hev_t : (fun t ↦ besselNegHalfVRho β (t, ρ)) =ᶠ[𝓝 x₀]
      fun t ↦ partialRho (besselNegHalfPotential β) (t, ρ) :=
    (by fun_prop : ContinuousAt (fun t : ℝ ↦ (t, ρ)) x₀).eventually hevρ
  have hev_r : (fun r ↦ besselNegHalfVRho β (x₀, r)) =ᶠ[𝓝 ρ]
      fun r ↦ partialRho (besselNegHalfPotential β) (x₀, r) :=
    (by fun_prop : ContinuousAt (fun r : ℝ ↦ (x₀, r)) ρ).eventually hevρ
  have hsys := (isGASPEAt_zero_iff_isHarmonicMeridFieldSysAt
    (contDiffAt_besselNegHalfPotential hβ hρ x₀)).mp
    (isGASPEAt_zero_besselNegHalfPotential hβ hρ x₀)
  rw [isHarmonicMeridFieldSysAt_def] at hsys ⊢
  rw [heq0, show partialX0 (besselNegHalfVRho β) (x₀, ρ) =
      partialX0 (partialRho (besselNegHalfPotential β)) (x₀, ρ) by
      rw [partialX0_def, partialX0_def]; exact hev_t.deriv_eq,
    show partialRho (besselNegHalfVRho β) (x₀, ρ) =
      partialRho (partialRho (besselNegHalfPotential β)) (x₀, ρ) by
      rw [partialRho_def, partialRho_def]; exact hev_r.deriv_eq,
    hevρ.self_of_nhds]
  exact hsys

/-- For `0 < β` and `0 < cylRho x`, `besselNegHalfField β` satisfies the constant-weight static
potential field system at `x`. -/
theorem isStaticPotentialFieldAt_besselNegHalfField {β : ℝ} (hβ : 0 < β)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    IsStaticPotentialFieldAt (fun _ ↦ 1) (besselNegHalfField β) x := by
  rw [show besselNegHalfField β = harmonicMeridField (besselNegHalfV0 β) (besselNegHalfVRho β) from
    rfl, isStaticPotentialFieldAt_one_harmonicMeridField_iff hx
    ((contDiffAt_besselNegHalfV0 hβ hx (x 0)).differentiableAt one_ne_zero)
    ((contDiffAt_besselNegHalfVRho hβ hx (x 0)).differentiableAt one_ne_zero)]
  exact isHarmonicMeridFieldSysAt_besselNegHalf hβ hx (x 0)

private lemma besselNegHalfVRho_scaled {β x₀ ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) :
    besselNegHalfVRho β (x₀, ρ) = Real.exp (β * x₀) / Real.sqrt ρ * besselA β ρ ∧
      besselNegHalfVRho β (x₀, ρ) / ρ = Real.exp (β * x₀) / (ρ * Real.sqrt ρ) * besselA β ρ ∧
      besselNegHalfVRho β (x₀, ρ) / ρ + partialRho (besselNegHalfVRho β) (x₀, ρ) =
        Real.exp (β * x₀) / Real.sqrt ρ * besselB β ρ ∧
      partialX0 (besselNegHalfVRho β) (x₀, ρ) =
        Real.exp (β * x₀) / Real.sqrt ρ * (β * besselA β ρ) := by
  have hs : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  have hrp : ρ ^ (-1 / 2 : ℝ) = (Real.sqrt ρ)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hρ.le, Real.sqrt_eq_rpow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [besselNegHalfVRho_def, hrp]; dsimp [besselA]; field_simp [hs.ne']
  · rw [besselNegHalfVRho_def, hrp]; dsimp [besselA]; field_simp [hρ.ne', hs.ne']
  · rw [besselNegHalfVRho_def, partialRho_besselNegHalfVRho hβ hρ x₀, hrp]
    dsimp [besselB]; field_simp [hρ.ne', hs.ne']; ring
  · rw [partialX0_besselNegHalfVRho, hrp]; dsimp [besselA]; field_simp [hs.ne']

/-- Exact characteristic eigenvalue formulas for `besselNegHalfField β` (`0 < β`,
`0 < cylRho x`). -/
theorem eigenvalues_besselNegHalfField_iff {β : ℝ} (hβ : 0 < β)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) (μ : ℝ) :
    let x₀ := x 0; let ρ := cylRho x
    let A := β * deriv (Real.besselJ (-1 / 2)) (β * ρ) -
      1 / (2 * ρ) * Real.besselJ (-1 / 2) (β * ρ)
    let B := β ^ 2 * deriv (deriv (Real.besselJ (-1 / 2))) (β * ρ) +
      1 / (4 * ρ ^ 2) * Real.besselJ (-1 / 2) (β * ρ)
    (jacobianMatrix (besselNegHalfField β) x).charpoly.IsRoot μ ↔
      μ = Real.exp (β * x₀) / (ρ * Real.sqrt ρ) * A ∨
      μ = -(Real.exp (β * x₀) / (ρ * Real.sqrt ρ) * A) +
        Real.exp (β * x₀) / Real.sqrt ρ * Real.sqrt (β ^ 2 * A ^ 2 + B ^ 2) ∨
      μ = -(Real.exp (β * x₀) / (ρ * Real.sqrt ρ) * A) -
        Real.exp (β * x₀) / Real.sqrt ρ * Real.sqrt (β ^ 2 * A ^ 2 + B ^ 2) := by
  obtain ⟨_, hq, hsum, hdx0⟩ := besselNegHalfVRho_scaled (x₀ := x 0) hβ hx
  have hrad : Real.sqrt
      ((besselNegHalfVRho β (x 0, cylRho x) / cylRho x +
          partialRho (besselNegHalfVRho β) (x 0, cylRho x)) ^ 2 +
        partialX0 (besselNegHalfVRho β) (x 0, cylRho x) ^ 2) =
      Real.exp (β * x 0) / Real.sqrt (cylRho x) *
        Real.sqrt (β ^ 2 * besselA β (cylRho x) ^ 2 + besselB β (cylRho x) ^ 2) := by
    rw [hsum, hdx0, show (Real.exp (β * x 0) / Real.sqrt (cylRho x) * besselB β (cylRho x)) ^ 2 +
        (Real.exp (β * x 0) / Real.sqrt (cylRho x) * (β * besselA β (cylRho x))) ^ 2 =
      (Real.exp (β * x 0) / Real.sqrt (cylRho x)) ^ 2 *
        (β ^ 2 * besselA β (cylRho x) ^ 2 + besselB β (cylRho x) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  dsimp only
  rw [show besselNegHalfField β = harmonicMeridField (besselNegHalfV0 β) (besselNegHalfVRho β) from
    rfl, harmonicMeridEigenvalue_charpoly_isRoot_iff hx
      ((contDiffAt_besselNegHalfV0 hβ hx (x 0)).differentiableAt one_ne_zero)
      ((contDiffAt_besselNegHalfVRho hβ hx (x 0)).differentiableAt one_ne_zero)
      (isHarmonicMeridFieldSysAt_besselNegHalf hβ hx (x 0)), hrad, hq]
  rfl

/-- Exact degenerate-point equations for `besselNegHalfField β` (`0 < β`, `0 < cylRho x`). -/
theorem isDegeneratePoint_besselNegHalfField_iff {β : ℝ} (hβ : 0 < β)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    let ρ := cylRho x
    let A := β * deriv (Real.besselJ (-1 / 2)) (β * ρ) -
      1 / (2 * ρ) * Real.besselJ (-1 / 2) (β * ρ)
    let B := β ^ 2 * deriv (deriv (Real.besselJ (-1 / 2))) (β * ρ) +
      1 / (4 * ρ ^ 2) * Real.besselJ (-1 / 2) (β * ρ)
    IsDegeneratePoint (besselNegHalfField β) x ↔
      A = 0 ∨ (β ^ 2 - 1 / ρ ^ 2) * A ^ 2 + B ^ 2 = 0 := by
  obtain ⟨hv, hq, hsum, hdx0⟩ := besselNegHalfVRho_scaled (x₀ := x 0) hβ hx
  set ρ := cylRho x
  set c := Real.exp (β * x 0) / Real.sqrt ρ
  have hc : c ≠ 0 := div_ne_zero (Real.exp_pos _).ne' (Real.sqrt_pos.mpr hx).ne'
  have h2 : partialX0 (besselNegHalfVRho β) (x 0, ρ) ^ 2 +
      partialRho (besselNegHalfVRho β) (x 0, ρ) ^ 2 +
      2 * (besselNegHalfVRho β (x 0, ρ) / ρ) * partialRho (besselNegHalfVRho β) (x 0, ρ) =
      c ^ 2 * ((β ^ 2 - 1 / ρ ^ 2) * besselA β ρ ^ 2 + besselB β ρ ^ 2) := by
    have hid : partialX0 (besselNegHalfVRho β) (x 0, ρ) ^ 2 +
        partialRho (besselNegHalfVRho β) (x 0, ρ) ^ 2 +
        2 * (besselNegHalfVRho β (x 0, ρ) / ρ) * partialRho (besselNegHalfVRho β) (x 0, ρ) =
        partialX0 (besselNegHalfVRho β) (x 0, ρ) ^ 2 +
        (besselNegHalfVRho β (x 0, ρ) / ρ + partialRho (besselNegHalfVRho β) (x 0, ρ)) ^ 2 -
        (besselNegHalfVRho β (x 0, ρ) / ρ) ^ 2 := by ring
    rw [hid, hdx0, hsum, hq]; dsimp [c]; field_simp [hx.ne']; ring
  dsimp only
  rw [show besselNegHalfField β = harmonicMeridField (besselNegHalfV0 β) (besselNegHalfVRho β) from
    rfl, isDegeneratePoint_harmonicMeridField_iff hx
      ((contDiffAt_besselNegHalfV0 hβ hx (x 0)).differentiableAt one_ne_zero)
      ((contDiffAt_besselNegHalfVRho hβ hx (x 0)).differentiableAt one_ne_zero)
      (isHarmonicMeridFieldSysAt_besselNegHalf hβ hx (x 0)),
    h2, hv, mul_eq_zero, or_iff_right hc, mul_eq_zero, or_iff_right (pow_ne_zero 2 hc)]
  rfl

/-- Unit-parameter ($\beta = 1$) specialization of the Bessel $J_{-1/2}$ model (`0 < cylRho x`),
matching the unscaled displayed formulas literally. -/
theorem besselNegHalf_unit_specialization {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (μ : ℝ) :
    let x₀ := x 0; let ρ := cylRho x
    let A := deriv (Real.besselJ (-1 / 2)) ρ - 1 / (2 * ρ) * Real.besselJ (-1 / 2) ρ
    let B := deriv (deriv (Real.besselJ (-1 / 2))) ρ + 1 / (4 * ρ ^ 2) * Real.besselJ (-1 / 2) ρ
    besselNegHalfV0 1 (x₀, ρ) = Real.exp x₀ * ρ ^ (-1 / 2 : ℝ) * Real.besselJ (-1 / 2) ρ ∧
      besselNegHalfVRho 1 (x₀, ρ) = Real.exp x₀ * ρ ^ (-1 / 2 : ℝ) * A ∧
      partialX0 (besselNegHalfVRho 1) (x₀, ρ) = Real.exp x₀ * ρ ^ (-1 / 2 : ℝ) * A ∧
      partialRho (besselNegHalfVRho 1) (x₀, ρ) =
        Real.exp x₀ * ρ ^ (-1 / 2 : ℝ) *
          (deriv (deriv (Real.besselJ (-1 / 2))) ρ - 1 / ρ * deriv (Real.besselJ (-1 / 2)) ρ +
            3 / (4 * ρ ^ 2) * Real.besselJ (-1 / 2) ρ) ∧
      ((jacobianMatrix (besselNegHalfField 1) x).charpoly.IsRoot μ ↔
        μ = Real.exp x₀ / (ρ * Real.sqrt ρ) * A ∨
        μ = -(Real.exp x₀ / (ρ * Real.sqrt ρ) * A) +
          Real.exp x₀ / Real.sqrt ρ * Real.sqrt (A ^ 2 + B ^ 2) ∨
        μ = -(Real.exp x₀ / (ρ * Real.sqrt ρ) * A) -
          Real.exp x₀ / Real.sqrt ρ * Real.sqrt (A ^ 2 + B ^ 2)) ∧
      (IsDegeneratePoint (besselNegHalfField 1) x ↔
        A = 0 ∨ (1 - 1 / ρ ^ 2) * A ^ 2 + B ^ 2 = 0) :=
  ⟨by simp [besselNegHalfV0_def], by simp [besselNegHalfVRho_def],
    by simp [partialX0_besselNegHalfVRho],
    by simpa using partialRho_besselNegHalfVRho one_pos hx (x 0),
    by simpa using eigenvalues_besselNegHalfField_iff one_pos hx μ,
    by simpa using isDegeneratePoint_besselNegHalfField_iff one_pos hx⟩

/-- For every `0 < β`, `fun x ↦ quatConjVec (besselNegHalfField β x)` is a harmonic meridional
mapping of the first kind on the positive octant. -/
theorem isHarmonicMeridMappingFirstKindOn_besselNegHalf_octant {β : ℝ} (hβ : 0 < β) :
    IsHarmonicMeridMappingFirstKindOn (fun x ↦ quatConjVec (besselNegHalfField β x))
      {x : EuclideanSpace ℝ (Fin 4) | 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3} := by
  obtain ⟨hopen, hsc⟩ := isOpen_and_isSimplyConnected_harmonicMeridOctant
  rw [show (fun x ↦ quatConjVec (besselNegHalfField β x)) =
      harmonicMeridField (besselNegHalfV0 β) (fun q ↦ -besselNegHalfVRho β q) from
    funext (quatConjVec_harmonicMeridField _ _)]
  refine isHarmonicMeridMappingFirstKindOn_of_vekua hopen hsc
    (fun x hx ↦ ⟨hx.1.ne', hx.2.1.ne', hx.2.2.ne'⟩) (fun x hx ↦ ?_)
  have hxρ := cylRho_pos_of_three_pos hx.2.2
  exact ⟨contDiffAt_besselNegHalfV0 hβ hxρ (x 0),
    (contDiffAt_besselNegHalfVRho hβ hxρ (x 0)).neg,
    (isHarmonicVekuaMeridAt_neg_iff _ _ _).mpr
      (isHarmonicMeridFieldSysAt_besselNegHalf hβ hxρ (x 0))⟩

/-- For every `0 < β`, `besselNegHalfField β` is a harmonic meridional mapping of the second kind
on the positive octant. -/
theorem isHarmonicMeridMappingSecondKindOn_besselNegHalf_octant {β : ℝ} (hβ : 0 < β) :
    IsHarmonicMeridMappingSecondKindOn (besselNegHalfField β)
      {x : EuclideanSpace ℝ (Fin 4) | 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3} := by
  rw [show besselNegHalfField β =
      fun x ↦ quatConjVec (quatConjVec (besselNegHalfField β x)) from
    funext fun x ↦ (quatConjVec_involutive _).symm,
    isHarmonicMeridMappingSecondKindOn_quatConjVec_iff]
  exact isHarmonicMeridMappingFirstKindOn_besselNegHalf_octant hβ

/-- Concrete counterexample at $(\beta, x_0, \rho) = (2, 0, \pi / 2)$ proving that
$\partial_\rho g(0, \pi / 2)$ differs from the unscaled expression omitting $\beta$. -/
theorem besselNegHalf_unscaled_partialRho_counterexample :
    let β : ℝ := 2; let x₀ : ℝ := 0; let ρ : ℝ := Real.pi / 2
    0 < β ∧ 0 < ρ ∧
      Real.besselJ (-1 / 2) (β * ρ) = -Real.sqrt 2 / Real.pi ∧
      deriv (Real.besselJ (-1 / 2)) (β * ρ) = Real.sqrt 2 / (2 * Real.pi ^ 2) ∧
      partialRho (besselNegHalfPotential β) (x₀, ρ) ≠
        Real.exp (β * x₀) * ρ ^ (-1 / 2 : ℝ) *
          (deriv (Real.besselJ (-1 / 2)) (β * ρ) -
            1 / (2 * ρ) * Real.besselJ (-1 / 2) (β * ρ)) := by
  dsimp only
  have hβ : (0 : ℝ) < 2 := two_pos
  have hρ : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have hmul : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  have hsqrt_pi : Real.sqrt (2 / (Real.pi * Real.pi)) = Real.sqrt 2 / Real.pi := by
    rw [show 2 / (Real.pi * Real.pi) = 2 / Real.pi ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq Real.pi_pos.le]
  have hJ_neg : Real.besselJ (-1 / 2) Real.pi = -Real.sqrt 2 / Real.pi := by
    rw [Real.besselJ_neg_one_half Real.pi_pos, hsqrt_pi, Real.cos_pi]; ring
  have hJ_pos : Real.besselJ (1 / 2) Real.pi = 0 := by
    rw [Real.besselJ_one_half Real.pi_pos, Real.sin_pi, mul_zero]
  have hdJ : deriv (Real.besselJ (-1 / 2)) Real.pi = Real.sqrt 2 / (2 * Real.pi ^ 2) := by
    rw [Real.deriv_besselJ (-1 / 2) Real.pi_pos, show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring,
      hJ_neg, hJ_pos]; field_simp [Real.pi_pos.ne']; ring
  refine ⟨hβ, hρ, by rwa [hmul], by rwa [hmul], ?_⟩
  rw [partialRho_besselNegHalfPotential hβ hρ 0, besselNegHalfVRho_def, hmul, hdJ]
  dsimp only; rw [mul_zero, Real.exp_zero, one_mul]
  intro heq
  have hinner := mul_left_cancel₀ (Real.rpow_pos_of_pos hρ (-1 / 2 : ℝ)).ne' heq
  have hd_pos : 0 < Real.sqrt 2 / (2 * Real.pi ^ 2) := by positivity
  linarith

end Papers.arxiv_2111_01580
