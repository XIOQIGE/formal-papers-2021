module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose F. Carinena, Manuel F. Ranada, Mariano
   Santander, "Superintegrability of 3-dimensional Hamiltonian systems with conformally
   Euclidean metrics. Oscillator-related and Kepler-related systems", arXiv:2109.04937v1,
   https://arxiv.org/abs/2109.04937. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04937.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-!
# Conformally Euclidean 3D Smorodinsky–Winternitz Caged Oscillator

Formalization under standard Lean axioms of the three-dimensional conformally Euclidean
Smorodinsky–Winternitz caged oscillator from Section 2.2 of Cariñena, Rañada, and Santander
(`arXiv:2109.04937v1`): phase-space domain and octant decomposition, conformal Hamiltonian and
Euclidean limit (Eqs. (13)–(15)), the first involutive triple of $\lambda$-dependent quadratic
integrals $(K_{1\lambda}, K_{2\lambda}, K_{3\lambda})$ (Eq. (16)), the second triple of
$\lambda$-independent angular-momentum integrals $(K_{J1}, K_{J2}, K_{J3})$ (Eq. (17)), and
explicit counterexamples to the verbatim Eq. (16) centrifugal-term misprint. Maximal
superintegrability (Proposition 2) is proved in `SmorodinskyWinternitzSuperint`.

## Main declarations

- **Domain, octants & Hamiltonians**: `swDomain`, `swOctant`, `isOpen_swOctant`,
  `convex_swOctant`, `isPreconnected_swOctant`, `swOctant_subset_swDomain`,
  `swDomain_subset_iUnion_swOctant`, `iUnion_swOctant_eq`, `swMu`, `hamSW`, `hamSWMu`,
  `hamSWMuOn`, `tendsto_hamSWMu_zero`, `hasFDerivAt_hamSWMu`, `contDiffOn_hamSWMu`,
  `contMDiff_hamSWMuOn`.
- **Involutive quadratic triple**: `swCoupling`, `swQuad`, `swK1Lam`, `swK2Lam`, `swK3Lam`,
  `swInvolutiveIntegrals`, `swK1Lam_add_swK2Lam_add_swK3Lam`, `hasFDerivAt_swQuad`,
  `contDiffOn_swQuad`, `swQuad_signReflect`, `isFirstIntegral_swQuad`, `poissonBracket_swQuad`,
  `wedge_swQuad_ne_zero`, `isIntegrableSystem_swQuad`.
- **Angular-momentum triple**: `swKJ1`, `swKJ2`, `swKJ3`, `swKJ1_eq_kj1`, `swKJ2_eq_kj2`,
  `swKJ3_eq_kj3`, `isFirstIntegral_swKJ1`, `isFirstIntegral_swKJ2`, `isFirstIntegral_swKJ3`,
  `wedge_swKJ_ne_zero`.
- **Source erratum (Eq. (16))**: `swK2LamSourceVerbatim`,
  `swK2LamSourceVerbatim_counterexample_at`, `swK2LamSourceVerbatim_counterexample`,
  `swK2LamSourceVerbatim_counterexample_nondegenerate` — witnessing that the compiled misprint
  $k_2/x^2$ (in place of $k_3/y^2$) breaks $K_{1\lambda} + K_{2\lambda} + K_{3\lambda} = 2 H_\mu$,
  $\{K_{2\lambda}, H_\mu\} = 0$, and $\{K_{1\lambda}, K_{2\lambda}\} = 0$, both at
  $(0, 1, 0, 0, 0)$ and at strictly positive nondegenerate parameters $(1, 2, 1, 1, 1/4)$.
-/

public section

open Filter Function Module Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2109_04937

/-! ### Phase-space domain, octants, and Hamiltonians -/

section DomainAndHamiltonian

private lemma contDiff_qCoord (i : Fin 3) : ContDiff ℝ ω (fun y : Phase3 ↦ y.1 i) := by
  have h : (fun y : Phase3 ↦ y.1 i) = qProj i := funext fun y ↦ (qProj_apply i y).symm
  rw [h]; exact (qProj i).contDiff

private lemma contDiff_pCoord (i : Fin 3) : ContDiff ℝ ω (fun y : Phase3 ↦ y.2 i) := by
  have h : (fun y : Phase3 ↦ y.2 i) = pProj i := funext fun y ↦ (pProj_apply i y).symm
  rw [h]; exact (pProj i).contDiff

/-- Squared norm of a diagonal position vector `!₂[ε, ε, ε]` in `E3`. -/
theorem norm_sq_diag_e3 (ε : ℝ) : ‖(!₂[ε, ε, ε] : E3)‖ ^ 2 = 3 * ε ^ 2 := by
  rw [norm_sq_eq_coords]; simp; ring

/-- Open phase-space domain for the conformally Euclidean Smorodinsky–Winternitz system:
nonvanishing Cartesian coordinates `x, y, z ≠ 0` and positive conformal denominator
`1 - λ (x² + y² + z²) > 0`. -/
def swDomain (lam : ℝ) : TopologicalSpace.Opens Phase3 :=
  ⟨{z : Phase3 | z.1 0 ≠ 0 ∧ z.1 1 ≠ 0 ∧ z.1 2 ≠ 0 ∧ 0 < 1 - lam * ‖z.1‖ ^ 2}, by
    have h0 : IsOpen {z : Phase3 | z.1 0 ≠ 0} := isOpen_ne.preimage (contDiff_qCoord 0).continuous
    have h1 : IsOpen {z : Phase3 | z.1 1 ≠ 0} := isOpen_ne.preimage (contDiff_qCoord 1).continuous
    have h2 : IsOpen {z : Phase3 | z.1 2 ≠ 0} := isOpen_ne.preimage (contDiff_qCoord 2).continuous
    have h3 : IsOpen {z : Phase3 | 0 < 1 - lam * ‖z.1‖ ^ 2} :=
      isOpen_lt continuous_const
        (continuous_const.sub (continuous_const.mul (continuous_fst.norm.pow 2)))
    simpa only [Set.ofPred_and] using h0.inter (h1.inter (h2.inter h3))⟩

/-- Membership characterization for `swDomain`. -/
@[simp, grind =]
theorem mem_swDomain_iff (lam : ℝ) (z : Phase3) :
    z ∈ swDomain lam ↔ z.1 0 ≠ 0 ∧ z.1 1 ≠ 0 ∧ z.1 2 ≠ 0 ∧ 0 < 1 - lam * ‖z.1‖ ^ 2 := by rfl

/-- Every point of `swDomain lam` has nonvanishing Cartesian position coordinates. -/
theorem swDomain_coord_ne_zero {lam : ℝ} {z : Phase3} (hz : z ∈ swDomain lam) (i : Fin 3) :
    z.1 i ≠ 0 := by
  rw [mem_swDomain_iff] at hz; fin_cases i <;> tauto

/-- Every point of `swDomain lam` satisfies `0 < 1 - lam * ‖q‖²`. -/
theorem swDomain_one_sub_pos {lam : ℝ} {z : Phase3} (hz : z ∈ swDomain lam) :
    0 < 1 - lam * ‖z.1‖ ^ 2 :=
  (mem_swDomain_iff lam z).mp hz |>.2.2.2

/-- Sign-selected open octant in `swDomain lam` indexed by `ε : Fin 3 → Bool`. -/
def swOctant (lam : ℝ) (ε : Fin 3 → Bool) : Set Phase3 :=
  octantPhaseSet ε (fun q ↦ 0 < 1 - lam * ‖q‖ ^ 2)

/-- Definitional identification of `swOctant` as an `octantPhaseSet`. -/
theorem swOctant_def (lam : ℝ) (ε : Fin 3 → Bool) :
    swOctant lam ε = octantPhaseSet ε (fun q ↦ 0 < 1 - lam * ‖q‖ ^ 2) := by rfl

/-- Membership characterization for `swOctant`. -/
@[simp, grind =]
theorem mem_swOctant_iff (lam : ℝ) (ε : Fin 3 → Bool) (z : Phase3) :
    z ∈ swOctant lam ε ↔
      (∀ i : Fin 3, if ε i then 0 < z.1 i else z.1 i < 0) ∧ 0 < 1 - lam * ‖z.1‖ ^ 2 := by
  rw [swOctant_def, mem_octantPhaseSet_iff]

private theorem convex_swConfBall (lam : ℝ) :
    Convex ℝ {q : E3 | 0 < 1 - lam * ‖q‖ ^ 2} := by
  intro x hx y hy a b ha hb hab
  change 0 < 1 - lam * ‖a • x + b • y‖ ^ 2
  by_cases hlam : 0 ≤ lam
  · have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq1 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hsq2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have hdiff : (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 =
          a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
      rw [hab, one_mul] at hdiff; nlinarith [mul_nonneg ha hb, sq_nonneg (‖x‖ - ‖y‖)]
    have hcomb : 0 < a * (1 - lam * ‖x‖ ^ 2) + b * (1 - lam * ‖y‖ ^ 2) := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · rw [zero_add] at hab; rw [hab, zero_mul, zero_add, one_mul]; exact hy
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
    nlinarith [mul_le_mul_of_nonneg_left (hsq1.trans hsq2) hlam]
  · nlinarith [sq_nonneg ‖a • x + b • y‖]

/-- Each sign octant `swOctant lam ε` is open in `Phase3`. -/
theorem isOpen_swOctant (lam : ℝ) (ε : Fin 3 → Bool) : IsOpen (swOctant lam ε) := by
  rw [swOctant_def]
  exact isOpen_octantPhaseSet ε (isOpen_lt continuous_const
    (continuous_const.sub (continuous_const.mul (continuous_norm.pow 2))))

/-- Each sign octant `swOctant lam ε` is convex in `Phase3`. -/
theorem convex_swOctant (lam : ℝ) (ε : Fin 3 → Bool) : Convex ℝ (swOctant lam ε) := by
  have hoct : Convex ℝ {q : E3 | ∀ i : Fin 3, if ε i then 0 < q i else q i < 0} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab i
    have h₁ := hq₁ i; have h₂ := hq₂ i
    cases h : ε i <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ ⊢
    · exact convex_Iio (0 : ℝ) h₁ h₂ ha hb hab
    · exact convex_Ioi (0 : ℝ) h₁ h₂ ha hb hab
  have hprod : swOctant lam ε = ({q : E3 | ∀ i : Fin 3, if ε i then 0 < q i else q i < 0} ∩
      {q : E3 | 0 < 1 - lam * ‖q‖ ^ 2}) ×ˢ Set.univ := by ext qp; simp [mem_swOctant_iff]
  rw [hprod]; exact (hoct.inter (convex_swConfBall lam)).prod convex_univ

/-- Each sign octant `swOctant lam ε` is preconnected. -/
theorem isPreconnected_swOctant (lam : ℝ) (ε : Fin 3 → Bool) :
    IsPreconnected (swOctant lam ε) := by
  rw [swOctant_def]; exact isPreconnected_octantPhaseSet_convex ε (convex_swConfBall lam)

/-- Every sign octant is contained in `swDomain lam`. -/
theorem swOctant_subset_swDomain (lam : ℝ) (ε : Fin 3 → Bool) :
    swOctant lam ε ⊆ swDomain lam := by
  intro z hz
  rw [mem_swOctant_iff] at hz
  have hcoord : ∀ i : Fin 3, z.1 i ≠ 0 := fun i ↦ by
    have h := hz.1 i
    cases hε : ε i <;> simp only [hε, Bool.false_eq_true, ↓reduceIte] at h
    · exact ne_of_lt h
    · exact ne_of_gt h
  exact (mem_swDomain_iff lam z).mpr ⟨hcoord 0, hcoord 1, hcoord 2, hz.2⟩

/-- The eight open convex octants `swOctant lam ε` cover `swDomain lam`. -/
theorem swDomain_subset_iUnion_swOctant (lam : ℝ) :
    (swDomain lam : Set Phase3) ⊆ ⋃ ε : Fin 3 → Bool, swOctant lam ε := by
  intro z hz
  obtain ⟨ε, hε⟩ := exists_octantPhaseSet_of_ne_zero (P := fun q : E3 ↦ 0 < 1 - lam * ‖q‖ ^ 2)
    (swDomain_coord_ne_zero hz) (swDomain_one_sub_pos hz)
  exact Set.mem_iUnion.mpr ⟨ε, hε⟩

/-- `swDomain lam` equals the union of the eight sign octants `swOctant lam ε`. -/
theorem iUnion_swOctant_eq (lam : ℝ) :
    (⋃ ε : Fin 3 → Bool, swOctant lam ε) = swDomain lam :=
  Set.Subset.antisymm (Set.iUnion_subset fun ε ↦ swOctant_subset_swDomain lam ε)
    (swDomain_subset_iUnion_swOctant lam)

/-- Conformal multiplier `μ(q) = (1 - λ ‖q‖²)⁻¹`. -/
def swMu (lam : ℝ) (z : Phase3) : ℝ := (1 - lam * ‖z.1‖ ^ 2)⁻¹

/-- Evaluation lemma for `swMu`. -/
@[simp, grind =]
theorem swMu_apply (lam : ℝ) (z : Phase3) : swMu lam z = (1 - lam * ‖z.1‖ ^ 2)⁻¹ := by rfl

/-- Euclidean three-dimensional Smorodinsky–Winternitz caged oscillator Hamiltonian. -/
def hamSW (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) : ℝ :=
  (1 / 2 : ℝ) * ‖z.2‖ ^ 2 +
    (k₁ * ‖z.1‖ ^ 2 + k₂ / z.1 0 ^ 2 + k₃ / z.1 1 ^ 2 + k₄ / z.1 2 ^ 2)

/-- Evaluation lemma for `hamSW`. -/
theorem hamSW_apply (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) :
    hamSW k₁ k₂ k₃ k₄ z = (1 / 2 : ℝ) * ‖z.2‖ ^ 2 +
      (k₁ * ‖z.1‖ ^ 2 + k₂ / z.1 0 ^ 2 + k₃ / z.1 1 ^ 2 + k₄ / z.1 2 ^ 2) := by rfl

/-- Conformally Euclidean Smorodinsky–Winternitz Hamiltonian `H_μ = μ H` on `Phase3`. -/
def hamSWMu (k₁ k₂ k₃ k₄ lam : ℝ) (z : Phase3) : ℝ := swMu lam z * hamSW k₁ k₂ k₃ k₄ z

/-- Evaluation lemma for `hamSWMu`. -/
theorem hamSWMu_apply (k₁ k₂ k₃ k₄ lam : ℝ) (z : Phase3) :
    hamSWMu k₁ k₂ k₃ k₄ lam z = swMu lam z * hamSW k₁ k₂ k₃ k₄ z := by rfl

/-- Restriction of `hamSWMu` to the open domain `swDomain lam`. -/
def hamSWMuOn (k₁ k₂ k₃ k₄ lam : ℝ) (z : swDomain lam) : ℝ := hamSWMu k₁ k₂ k₃ k₄ lam z.1

/-- Evaluation lemma for `hamSWMuOn`. -/
@[simp, grind =]
theorem hamSWMuOn_apply (k₁ k₂ k₃ k₄ lam : ℝ) (z : swDomain lam) :
    hamSWMuOn k₁ k₂ k₃ k₄ lam z = hamSWMu k₁ k₂ k₃ k₄ lam z.1 := by rfl

/-- Euclidean limit: as `λ → 0`, the conformal Hamiltonian `H_μ` converges to `H`. -/
theorem tendsto_hamSWMu_zero (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) :
    Filter.Tendsto (fun lam ↦ hamSWMu k₁ k₂ k₃ k₄ lam z) (nhds 0)
      (nhds (hamSW k₁ k₂ k₃ k₄ z)) := by
  have hcont : Continuous fun lam : ℝ ↦ 1 - lam * ‖z.1‖ ^ 2 := by fun_prop
  have hden : Filter.Tendsto (fun lam : ℝ ↦ 1 - lam * ‖z.1‖ ^ 2) (nhds 0) (nhds 1) := by
    simpa using hcont.tendsto 0
  have hmu : Filter.Tendsto (fun lam ↦ swMu lam z) (nhds 0) (nhds 1) := by
    simpa [swMu_apply] using hden.inv₀ one_ne_zero
  simpa [hamSWMu_apply] using hmu.mul_const (hamSW k₁ k₂ k₃ k₄ z)

end DomainAndHamiltonian

/-! ### Phase-space derivatives and analyticity of the conformal Hamiltonian -/

section HamiltonianCalculus

/-- Coupling vector `(k₂, k₃, k₄)` indexed by `Fin 3`. -/
def swCoupling (k₂ k₃ k₄ : ℝ) : Fin 3 → ℝ := ![k₂, k₃, k₄]

/-- Definitional formula for `swCoupling`. -/
theorem swCoupling_def (k₂ k₃ k₄ : ℝ) : swCoupling k₂ k₃ k₄ = ![k₂, k₃, k₄] := by rfl

/-- Zero-th entry of `swCoupling`. -/
@[simp, grind =]
theorem swCoupling_zero (k₂ k₃ k₄ : ℝ) : swCoupling k₂ k₃ k₄ 0 = k₂ := by rfl

/-- First entry of `swCoupling`. -/
@[simp, grind =]
theorem swCoupling_one (k₂ k₃ k₄ : ℝ) : swCoupling k₂ k₃ k₄ 1 = k₃ := by rfl

/-- Second entry of `swCoupling`. -/
@[simp, grind =]
theorem swCoupling_two (k₂ k₃ k₄ : ℝ) : swCoupling k₂ k₃ k₄ 2 = k₄ := by rfl

/-- Position gradient of the Euclidean Smorodinsky–Winternitz Hamiltonian `hamSW`. -/
def hamSWGradQ (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) : E3 :=
  (2 * k₁) • z.1 + (-2 * k₂ / z.1 0 ^ 3) • e3 0 +
    (-2 * k₃ / z.1 1 ^ 3) • e3 1 + (-2 * k₄ / z.1 2 ^ 3) • e3 2

/-- Definitional formula for `hamSWGradQ`. -/
theorem hamSWGradQ_def (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) :
    hamSWGradQ k₁ k₂ k₃ k₄ z =
      (2 * k₁) • z.1 + (-2 * k₂ / z.1 0 ^ 3) • e3 0 +
        (-2 * k₃ / z.1 1 ^ 3) • e3 1 + (-2 * k₄ / z.1 2 ^ 3) • e3 2 := by rfl

/-- Coordinate evaluation of the position gradient `hamSWGradQ`. -/
theorem hamSWGradQ_apply (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) (i : Fin 3) :
    hamSWGradQ k₁ k₂ k₃ k₄ z i =
      2 * k₁ * z.1 i - 2 * swCoupling k₂ k₃ k₄ i / z.1 i ^ 3 := by
  rw [hamSWGradQ_def]; fin_cases i <;> (simp [e3_apply]; ring)

/-- Inner product of `e3 i` with the position gradient `hamSWGradQ`. -/
theorem inner_e3_hamSWGradQ (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) (i : Fin 3) :
    ⟪e3 i, hamSWGradQ k₁ k₂ k₃ k₄ z⟫ =
      2 * k₁ * z.1 i - 2 * swCoupling k₂ k₃ k₄ i / z.1 i ^ 3 := by
  rw [inner_e3_left, hamSWGradQ_apply]

/-- Fréchet derivative of the conformal multiplier `swMu lam`. -/
theorem hasFDerivAt_swMu (lam : ℝ) {z : Phase3} (hz : 1 - lam * ‖z.1‖ ^ 2 ≠ 0) :
    HasFDerivAt (swMu lam)
      ((innerSL ℝ ((2 * lam * swMu lam z ^ 2) • z.1)).coprod (innerSL ℝ (0 : E3))) z := by
  have hden : HasFDerivAt (fun y : Phase3 ↦ 1 - lam * ‖y.1‖ ^ 2)
      ((innerSL ℝ ((-2 * lam) • z.1)).coprod (innerSL ℝ (0 : E3))) z := by
    have hsub := (hasFDerivAt_const (1 : ℝ) z).sub ((hasFDerivAt_qNormSq z).const_mul lam)
    refine hsub.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
    simp only [sub_apply, zero_apply, smul_apply, ContinuousLinearMap.coprod_apply,
      innerSL_apply_apply, inner_zero_left, add_zero, smul_eq_mul, inner_smul_left, conj_trivial]
    ring
  have hfun : swMu lam = fun y : Phase3 ↦ (1 - lam * ‖y.1‖ ^ 2)⁻¹ := funext (swMu_apply lam)
  rw [hfun]
  refine ((hasDerivAt_inv hz).comp_hasFDerivAt z hden).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_left,
    add_zero, smul_eq_mul, inner_smul_left, conj_trivial]
  field_simp [hz]

/-- Fréchet derivative of the Euclidean Smorodinsky–Winternitz Hamiltonian `hamSW`. -/
theorem hasFDerivAt_hamSW (k₁ k₂ k₃ k₄ : ℝ) {z : Phase3}
    (hz0 : z.1 0 ≠ 0) (hz1 : z.1 1 ≠ 0) (hz2 : z.1 2 ≠ 0) :
    HasFDerivAt (hamSW k₁ k₂ k₃ k₄)
      ((innerSL ℝ (hamSWGradQ k₁ k₂ k₃ k₄ z)).coprod (innerSL ℝ z.2)) z := by
  have hT := (hasFDerivAt_pNormSq z).const_mul (1 / 2 : ℝ)
  have hV := ((((hasFDerivAt_qNormSq z).const_mul k₁).add
    (hasFDerivAt_const_div_qSq k₂ 0 hz0)).add
    (hasFDerivAt_const_div_qSq k₃ 1 hz1)).add
    (hasFDerivAt_const_div_qSq k₄ 2 hz2)
  have hfun : hamSW k₁ k₂ k₃ k₄ = fun y : Phase3 ↦ (1 / 2 : ℝ) * ‖y.2‖ ^ 2 +
      (k₁ * ‖y.1‖ ^ 2 + k₂ / y.1 0 ^ 2 + k₃ / y.1 1 ^ 2 + k₄ / y.1 2 ^ 2) :=
    funext (hamSW_apply k₁ k₂ k₃ k₄)
  rw [hfun]
  refine (hT.add hV).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [hamSWGradQ_def, add_apply, smul_apply, ContinuousLinearMap.coprod_apply,
    innerSL_apply_apply, inner_zero_left, add_zero, zero_add, smul_eq_mul,
    inner_add_left, inner_smul_left, conj_trivial]
  ring

/-- Fréchet derivative of the conformal Hamiltonian `hamSWMu` on `swDomain lam`. -/
theorem hasFDerivAt_hamSWMu (k₁ k₂ k₃ k₄ lam : ℝ) {z : Phase3} (hz : z ∈ swDomain lam) :
    HasFDerivAt (hamSWMu k₁ k₂ k₃ k₄ lam)
      ((innerSL ℝ (swMu lam z • hamSWGradQ k₁ k₂ k₃ k₄ z +
          hamSW k₁ k₂ k₃ k₄ z • ((2 * lam * swMu lam z ^ 2) • z.1))).coprod
        (innerSL ℝ (swMu lam z • z.2))) z := by
  have hμ := hasFDerivAt_swMu lam (swDomain_one_sub_pos hz).ne'
  have hH := hasFDerivAt_hamSW k₁ k₂ k₃ k₄ (swDomain_coord_ne_zero hz 0)
    (swDomain_coord_ne_zero hz 1) (swDomain_coord_ne_zero hz 2)
  have hfun : hamSWMu k₁ k₂ k₃ k₄ lam = fun y ↦ swMu lam y * hamSW k₁ k₂ k₃ k₄ y :=
    funext (hamSWMu_apply k₁ k₂ k₃ k₄ lam)
  rw [hfun]
  refine (hμ.mul hH).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    inner_zero_left, add_zero, smul_eq_mul, inner_add_left, inner_smul_left, conj_trivial]
  ring

/-- Real-analyticity (`C^ω`) of `hamSWMu` on `swDomain lam`. -/
theorem contDiffOn_hamSWMu (k₁ k₂ k₃ k₄ lam : ℝ) :
    ContDiffOn ℝ ω (hamSWMu k₁ k₂ k₃ k₄ lam) (swDomain lam) := by
  have hqNormSq : ContDiff ℝ ω (fun y : Phase3 ↦ ‖y.1‖ ^ 2) :=
    contDiff_norm_sq_e3.comp (ContinuousLinearMap.fst ℝ E3 E3).contDiff
  have hpNormSq : ContDiff ℝ ω (fun y : Phase3 ↦ ‖y.2‖ ^ 2) :=
    contDiff_norm_sq_e3.comp (ContinuousLinearMap.snd ℝ E3 E3).contDiff
  have hμ : ContDiffOn ℝ ω (swMu lam) (swDomain lam) := by
    have hfun : swMu lam = fun y : Phase3 ↦ (1 - lam * ‖y.1‖ ^ 2)⁻¹ := funext (swMu_apply lam)
    rw [hfun]
    exact (contDiff_const.sub (contDiff_const.mul hqNormSq)).contDiffOn.inv
      fun z hz ↦ (swDomain_one_sub_pos hz).ne'
  have hdiv : ∀ (c : ℝ) (i : Fin 3),
      ContDiffOn ℝ ω (fun y : Phase3 ↦ c / y.1 i ^ 2) (swDomain lam) := fun c i ↦
    contDiffOn_const.div ((contDiff_qCoord i).pow 2).contDiffOn
      fun z hz ↦ pow_ne_zero 2 (swDomain_coord_ne_zero hz i)
  have hH : ContDiffOn ℝ ω (hamSW k₁ k₂ k₃ k₄) (swDomain lam) := by
    have hfun : hamSW k₁ k₂ k₃ k₄ = fun y : Phase3 ↦ (1 / 2 : ℝ) * ‖y.2‖ ^ 2 +
        (k₁ * ‖y.1‖ ^ 2 + k₂ / y.1 0 ^ 2 + k₃ / y.1 1 ^ 2 + k₄ / y.1 2 ^ 2) :=
      funext (hamSW_apply k₁ k₂ k₃ k₄)
    rw [hfun]
    exact ((contDiff_const.mul hpNormSq).contDiffOn).add
      (((((contDiff_const.mul hqNormSq).contDiffOn).add
        (hdiv k₂ 0)).add (hdiv k₃ 1)).add (hdiv k₄ 2))
  have hfun : hamSWMu k₁ k₂ k₃ k₄ lam = fun y ↦ swMu lam y * hamSW k₁ k₂ k₃ k₄ y :=
    funext (hamSWMu_apply k₁ k₂ k₃ k₄ lam)
  rw [hfun]
  exact hμ.mul hH

/-- Smoothness of `hamSWMuOn` as a manifold map on `swDomain lam`. -/
theorem contMDiff_hamSWMuOn (k₁ k₂ k₃ k₄ lam : ℝ) :
    ContMDiff 𝓘(ℝ, Phase3) 𝓘(ℝ) ∞ (hamSWMuOn k₁ k₂ k₃ k₄ lam) := by
  have hfun : hamSWMuOn k₁ k₂ k₃ k₄ lam = fun z : swDomain lam ↦ hamSWMu k₁ k₂ k₃ k₄ lam z.1 :=
    funext (hamSWMuOn_apply k₁ k₂ k₃ k₄ lam)
  rw [hfun]
  exact contMDiff_on_open (contDiffOn_hamSWMu k₁ k₂ k₃ k₄ lam)

end HamiltonianCalculus

/-! ### First set of three `λ`-dependent involutive integrals (Eq. (16)) -/

section QuadIntegrals

/-- General `λ`-dependent quadratic integral component `K_{iλ}` in Cartesian coordinates. -/
def swQuad (i : Fin 3) (k₁ c_i lam : ℝ) (Hμ : Phase3 → ℝ) (z : Phase3) : ℝ :=
  z.2 i ^ 2 + 2 * (k₁ * z.1 i ^ 2 + c_i / z.1 i ^ 2) + 2 * lam * z.1 i ^ 2 * Hμ z

/-- Evaluation lemma for `swQuad`. -/
theorem swQuad_apply (i : Fin 3) (k₁ c_i lam : ℝ) (Hμ : Phase3 → ℝ) (z : Phase3) :
    swQuad i k₁ c_i lam Hμ z =
      z.2 i ^ 2 + 2 * (k₁ * z.1 i ^ 2 + c_i / z.1 i ^ 2) + 2 * lam * z.1 i ^ 2 * Hμ z := by rfl

/-- First `λ`-dependent quadratic integral `K_{1λ}`. -/
def swK1Lam (k₁ k₂ lam : ℝ) (Hμ : Phase3 → ℝ) (z : Phase3) : ℝ := swQuad 0 k₁ k₂ lam Hμ z

/-- Definitional formula for `swK1Lam`. -/
theorem swK1Lam_def (k₁ k₂ lam : ℝ) (Hμ : Phase3 → ℝ) :
    swK1Lam k₁ k₂ lam Hμ = swQuad 0 k₁ k₂ lam Hμ := by rfl

/-- Evaluation lemma for `swK1Lam`. -/
@[simp, grind =]
theorem swK1Lam_apply (k₁ k₂ lam : ℝ) (Hμ : Phase3 → ℝ) (z : Phase3) :
    swK1Lam k₁ k₂ lam Hμ z = swQuad 0 k₁ k₂ lam Hμ z := by rfl

/-- Second `λ`-dependent quadratic integral `K_{2λ}` (with centrifugal term `k₃ / y²`). -/
def swK2Lam (k₁ k₃ lam : ℝ) (Hμ : Phase3 → ℝ) (z : Phase3) : ℝ := swQuad 1 k₁ k₃ lam Hμ z

/-- Definitional formula for `swK2Lam`. -/
theorem swK2Lam_def (k₁ k₃ lam : ℝ) (Hμ : Phase3 → ℝ) :
    swK2Lam k₁ k₃ lam Hμ = swQuad 1 k₁ k₃ lam Hμ := by rfl

/-- Evaluation lemma for `swK2Lam`. -/
@[simp, grind =]
theorem swK2Lam_apply (k₁ k₃ lam : ℝ) (Hμ : Phase3 → ℝ) (z : Phase3) :
    swK2Lam k₁ k₃ lam Hμ z = swQuad 1 k₁ k₃ lam Hμ z := by rfl

/-- Third `λ`-dependent quadratic integral `K_{3λ}`. -/
def swK3Lam (k₁ k₄ lam : ℝ) (Hμ : Phase3 → ℝ) (z : Phase3) : ℝ := swQuad 2 k₁ k₄ lam Hμ z

/-- Definitional formula for `swK3Lam`. -/
theorem swK3Lam_def (k₁ k₄ lam : ℝ) (Hμ : Phase3 → ℝ) :
    swK3Lam k₁ k₄ lam Hμ = swQuad 2 k₁ k₄ lam Hμ := by rfl

/-- Evaluation lemma for `swK3Lam`. -/
@[simp, grind =]
theorem swK3Lam_apply (k₁ k₄ lam : ℝ) (Hμ : Phase3 → ℝ) (z : Phase3) :
    swK3Lam k₁ k₄ lam Hμ z = swQuad 2 k₁ k₄ lam Hμ z := by rfl

/-- Family of three `λ`-dependent quadratic integrals `(K_{1λ}, K_{2λ}, K_{3λ})` on
`swDomain lam`. -/
def swInvolutiveIntegrals (k₁ k₂ k₃ k₄ lam : ℝ) (z : swDomain lam) : Fin 3 → ℝ :=
  ![swK1Lam k₁ k₂ lam (hamSWMu k₁ k₂ k₃ k₄ lam) z.1,
    swK2Lam k₁ k₃ lam (hamSWMu k₁ k₂ k₃ k₄ lam) z.1,
    swK3Lam k₁ k₄ lam (hamSWMu k₁ k₂ k₃ k₄ lam) z.1]

/-- Coordinate evaluation of `swInvolutiveIntegrals` in terms of `swQuad`. -/
@[simp, grind =]
theorem swInvolutiveIntegrals_apply (k₁ k₂ k₃ k₄ lam : ℝ) (z : swDomain lam) (i : Fin 3) :
    swInvolutiveIntegrals k₁ k₂ k₃ k₄ lam z i =
      swQuad i k₁ (swCoupling k₂ k₃ k₄ i) lam (hamSWMu k₁ k₂ k₃ k₄ lam) z.1 := by
  fin_cases i <;> rfl

/-- Sum identity `K_{1λ} + K_{2λ} + K_{3λ} = 2 H_μ` on `swDomain lam`. -/
theorem swK1Lam_add_swK2Lam_add_swK3Lam (k₁ k₂ k₃ k₄ lam : ℝ) {z : Phase3}
    (hz : z ∈ swDomain lam) :
    swK1Lam k₁ k₂ lam (hamSWMu k₁ k₂ k₃ k₄ lam) z +
      swK2Lam k₁ k₃ lam (hamSWMu k₁ k₂ k₃ k₄ lam) z +
      swK3Lam k₁ k₄ lam (hamSWMu k₁ k₂ k₃ k₄ lam) z =
      2 * hamSWMu k₁ k₂ k₃ k₄ lam z := by
  have hden : 1 - lam * ‖z.1‖ ^ 2 ≠ 0 := (swDomain_one_sub_pos hz).ne'
  have hq := norm_sq_eq_coords z.1; have hp := norm_sq_eq_coords z.2
  rw [hq] at hden
  simp only [swK1Lam_apply, swK2Lam_apply, swK3Lam_apply, swQuad_apply, hamSWMu_apply,
    swMu_apply, hamSW_apply, hq, hp]
  field_simp [hden, swDomain_coord_ne_zero hz 0, swDomain_coord_ne_zero hz 1,
    swDomain_coord_ne_zero hz 2]
  ring

private def swQuadBase (i : Fin 3) (k₁ c_i : ℝ) (z : Phase3) : ℝ :=
  z.2 i ^ 2 + 2 * (k₁ * z.1 i ^ 2 + c_i / z.1 i ^ 2)

private def swQuadShift (i : Fin 3) (lam : ℝ) (z : Phase3) : ℝ :=
  2 * lam * z.1 i ^ 2

private lemma hasFDerivAt_swQuadBase (i : Fin 3) (k₁ c_i : ℝ) {z : Phase3} (hz : z.1 i ≠ 0) :
    HasFDerivAt (swQuadBase i k₁ c_i)
      ((innerSL ℝ ((4 * k₁ * z.1 i - 4 * c_i / z.1 i ^ 3) • e3 i)).coprod
        (innerSL ℝ ((2 * z.2 i) • e3 i))) z := by
  have hpot := ((hasFDerivAt_qSq i z).const_mul k₁).add (hasFDerivAt_const_div_qSq c_i i hz)
  refine ((hasFDerivAt_pSq i z).add (hpot.const_mul 2)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    inner_zero_left, zero_apply, add_zero, zero_add, smul_eq_mul, inner_smul_left, conj_trivial]
  ring

private lemma hasFDerivAt_swQuadShift (i : Fin 3) (lam : ℝ) (z : Phase3) :
    HasFDerivAt (swQuadShift i lam)
      ((innerSL ℝ ((4 * lam * z.1 i) • e3 i)).coprod 0) z := by
  refine ((hasFDerivAt_qSq i z).const_mul (2 * lam)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, zero_apply,
    add_zero, smul_eq_mul, inner_smul_left, conj_trivial]
  ring

/-- Fréchet derivative of `swQuad i k₁ c_i lam Hμ` at any point where `q_i ≠ 0`. -/
theorem hasFDerivAt_swQuad (i : Fin 3) (k₁ c_i lam : ℝ) {Hμ : Phase3 → ℝ}
    {Hμq Hμp : E3} {z : Phase3} (hz : z.1 i ≠ 0)
    (hHμ : HasFDerivAt Hμ ((innerSL ℝ Hμq).coprod (innerSL ℝ Hμp)) z) :
    HasFDerivAt (swQuad i k₁ c_i lam Hμ)
      ((innerSL ℝ ((4 * k₁ * z.1 i - 4 * c_i / z.1 i ^ 3 + 4 * lam * z.1 i * Hμ z) • e3 i +
          (2 * lam * z.1 i ^ 2) • Hμq)).coprod
        (innerSL ℝ ((2 * z.2 i) • e3 i + (2 * lam * z.1 i ^ 2) • Hμp))) z := by
  have h := (hasFDerivAt_swQuadBase i k₁ c_i hz).add ((hasFDerivAt_swQuadShift i lam z).mul hHμ)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [swQuadShift, add_apply, smul_apply, ContinuousLinearMap.coprod_apply,
    innerSL_apply_apply, zero_apply, add_zero, smul_eq_mul, inner_add_left, inner_smul_left,
    conj_trivial]
  ring

/-- Each `K_{iλ}` (`i : Fin 3`) is a first integral of `H_μ` on `swDomain lam`. -/
theorem isFirstIntegral_swQuad (k₁ k₂ k₃ k₄ lam : ℝ) (i : Fin 3) :
    (Dynamics.stdSymplecticFormOn E3 (swDomain lam)).IsFirstIntegral
      (hamSWMuOn k₁ k₂ k₃ k₄ lam)
      (Set.domRestrict (swDomain lam)
        (swQuad i k₁ (swCoupling k₂ k₃ k₄ i) lam (hamSWMu k₁ k₂ k₃ k₄ lam))) := by
  rw [TauCeti.SmoothTwoForm.isFirstIntegral_iff]
  intro z
  have hz : z.1 ∈ swDomain lam := z.2
  have hμ' : HasFDerivAt (swMu lam)
      ((innerSL ℝ ((2 * lam * swMu lam z.1 ^ 2) • z.1.1)).coprod 0) z.1 :=
    (hasFDerivAt_swMu lam (swDomain_one_sub_pos hz).ne').congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ by simp)
  have hH := hasFDerivAt_hamSW k₁ k₂ k₃ k₄ (swDomain_coord_ne_zero hz 0)
    (swDomain_coord_ne_zero hz 1) (swDomain_coord_ne_zero hz 2)
  have hF := hasFDerivAt_swQuadBase i k₁ (swCoupling k₂ k₃ k₄ i) (swDomain_coord_ne_zero hz i)
  have hf := hasFDerivAt_swQuadShift i lam z.1
  have hHμ := hasFDerivAt_hamSWMu k₁ k₂ k₃ k₄ lam hz
  have hQuad := hasFDerivAt_swQuad i k₁ (swCoupling k₂ k₃ k₄ i) lam
    (swDomain_coord_ne_zero hz i) hHμ
  change (Dynamics.stdSymplecticFormOn E3 (swDomain lam)).poissonBracket
    (Set.domRestrict (swDomain lam)
      (swQuad i k₁ (swCoupling k₂ k₃ k₄ i) lam (hamSWMu k₁ k₂ k₃ k₄ lam)))
    (Set.domRestrict (swDomain lam) (hamSWMu k₁ k₂ k₃ k₄ lam)) z = 0
  rw [stdSymplecticFormOn_poissonBracket_eq hQuad.differentiableAt hHμ.differentiableAt]
  have hconf := Dynamics.stdSymplecticForm_poissonBracket_conformal_ham hH hF hμ' hf
  have heq : (fun y ↦ swQuadBase i k₁ (swCoupling k₂ k₃ k₄ i) y +
      swQuadShift i lam y * (swMu lam y * hamSW k₁ k₂ k₃ k₄ y)) =
      swQuad i k₁ (swCoupling k₂ k₃ k₄ i) lam (hamSWMu k₁ k₂ k₃ k₄ lam) := rfl
  have heqH : (fun y ↦ swMu lam y * hamSW k₁ k₂ k₃ k₄ y) = hamSWMu k₁ k₂ k₃ k₄ lam := rfl
  rw [← heq, ← heqH, hconf]
  simp only [inner_smul_left, inner_smul_right, conj_trivial, inner_e3_left, hamSWGradQ_apply]
  ring

/-- The three `λ`-dependent quadratic integrals `K_{iλ}` Poisson-commute pairwise on
`swDomain lam`. -/
theorem poissonBracket_swQuad (k₁ k₂ k₃ k₄ lam : ℝ) (i j : Fin 3) (z : swDomain lam) :
    (Dynamics.stdSymplecticFormOn E3 (swDomain lam)).poissonBracket
      (Set.domRestrict (swDomain lam)
        (swQuad i k₁ (swCoupling k₂ k₃ k₄ i) lam (hamSWMu k₁ k₂ k₃ k₄ lam)))
      (Set.domRestrict (swDomain lam)
        (swQuad j k₁ (swCoupling k₂ k₃ k₄ j) lam (hamSWMu k₁ k₂ k₃ k₄ lam))) z = 0 := by
  have hz : z.1 ∈ swDomain lam := z.2
  have hHμ := hasFDerivAt_hamSWMu k₁ k₂ k₃ k₄ lam hz
  have hFi := hasFDerivAt_swQuadBase i k₁ (swCoupling k₂ k₃ k₄ i) (swDomain_coord_ne_zero hz i)
  have hFj := hasFDerivAt_swQuadBase j k₁ (swCoupling k₂ k₃ k₄ j) (swDomain_coord_ne_zero hz j)
  have hQi := hasFDerivAt_swQuad i k₁ (swCoupling k₂ k₃ k₄ i) lam
    (swDomain_coord_ne_zero hz i) hHμ
  have hQj := hasFDerivAt_swQuad j k₁ (swCoupling k₂ k₃ k₄ j) lam
    (swDomain_coord_ne_zero hz j) hHμ
  rw [stdSymplecticFormOn_poissonBracket_eq hQi.differentiableAt hQj.differentiableAt]
  have hpair := Dynamics.stdSymplecticForm_poissonBracket_conformal_pair hHμ hFi hFj
    (hasFDerivAt_swQuadShift i lam z.1) (hasFDerivAt_swQuadShift j lam z.1)
  have hfirst (m : Fin 3) : (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (fun y ↦ swQuadBase m k₁ (swCoupling k₂ k₃ k₄ m) y +
        swQuadShift m lam y * hamSWMu k₁ k₂ k₃ k₄ lam y) (hamSWMu k₁ k₂ k₃ k₄ lam) z.1 = 0 := by
    have hQm := hasFDerivAt_swQuad m k₁ (swCoupling k₂ k₃ k₄ m) lam
      (swDomain_coord_ne_zero hz m) hHμ
    change (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (swQuad m k₁ (swCoupling k₂ k₃ k₄ m) lam (hamSWMu k₁ k₂ k₃ k₄ lam))
      (hamSWMu k₁ k₂ k₃ k₄ lam) z.1 = 0
    rw [← stdSymplecticFormOn_poissonBracket_eq hQm.differentiableAt hHμ.differentiableAt]
    exact (TauCeti.SmoothTwoForm.isFirstIntegral_iff.1
      (isFirstIntegral_swQuad k₁ k₂ k₃ k₄ lam m)) z
  change (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
    (fun y ↦ swQuadBase i k₁ (swCoupling k₂ k₃ k₄ i) y +
      swQuadShift i lam y * hamSWMu k₁ k₂ k₃ k₄ lam y)
    (fun y ↦ swQuadBase j k₁ (swCoupling k₂ k₃ k₄ j) y +
      swQuadShift j lam y * hamSWMu k₁ k₂ k₃ k₄ lam y) z.1 = 0
  rw [hpair, hfirst i, hfirst j, mul_zero, mul_zero, sub_zero, add_zero]
  by_cases hij : i = j
  · subst hij
    rw [real_inner_comm ((2 * z.1.2 i) • e3 i)
      ((4 * k₁ * z.1.1 i - 4 * swCoupling k₂ k₃ k₄ i / z.1.1 i ^ 3) • e3 i),
      real_inner_comm ((2 * z.1.2 i) • e3 i) ((4 * lam * z.1.1 i) • e3 i)]
    ring
  · have horth : ⟪e3 i, e3 j⟫ = 0 := by
      rw [inner_e3_left, e3_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    simp only [inner_smul_left, inner_smul_right, horth, mul_zero, sub_zero, add_zero]

/-- Real-analyticity (`C^ω`) of `swQuad i k₁ c_i lam Hμ` on `swDomain lam`. -/
theorem contDiffOn_swQuad (i : Fin 3) (k₁ c_i lam : ℝ) {Hμ : Phase3 → ℝ}
    (hHμ : ContDiffOn ℝ ω Hμ (swDomain lam)) :
    ContDiffOn ℝ ω (swQuad i k₁ c_i lam Hμ) (swDomain lam) := by
  have hp2 : ContDiffOn ℝ ω (fun y : Phase3 ↦ y.2 i ^ 2) (swDomain lam) :=
    ((contDiff_pCoord i).pow 2).contDiffOn
  have hq2 : ContDiffOn ℝ ω (fun y : Phase3 ↦ y.1 i ^ 2) (swDomain lam) :=
    ((contDiff_qCoord i).pow 2).contDiffOn
  have hdiv : ContDiffOn ℝ ω (fun y : Phase3 ↦ c_i / y.1 i ^ 2) (swDomain lam) :=
    contDiffOn_const.div hq2 fun z hz ↦ pow_ne_zero 2 (swDomain_coord_ne_zero hz i)
  have hfun : swQuad i k₁ c_i lam Hμ = fun y : Phase3 ↦
      y.2 i ^ 2 + 2 * (k₁ * y.1 i ^ 2 + c_i / y.1 i ^ 2) + 2 * lam * y.1 i ^ 2 * Hμ y :=
    funext (swQuad_apply i k₁ c_i lam Hμ)
  rw [hfun]
  exact (hp2.add (contDiffOn_const.mul ((contDiffOn_const.mul hq2).add hdiv))).add
    ((contDiffOn_const.mul hq2).mul hHμ)

/-- Real-analyticity (`C^ω`) of the triple `(K_{1λ}, K_{2λ}, K_{3λ})` on `swDomain lam`. -/
theorem contDiffOn_swQuadVec (k₁ k₂ k₃ k₄ lam : ℝ) :
    ContDiffOn ℝ ω (fun z : Phase3 ↦ (fun i : Fin 3 ↦
      swQuad i k₁ (swCoupling k₂ k₃ k₄ i) lam (hamSWMu k₁ k₂ k₃ k₄ lam) z))
      (swDomain lam) :=
  contDiffOn_pi.2 fun i ↦
    contDiffOn_swQuad i k₁ (swCoupling k₂ k₃ k₄ i) lam (contDiffOn_hamSWMu k₁ k₂ k₃ k₄ lam)

/-- Each `λ`-dependent quadratic integral `K_{iλ}` is invariant under coordinate sign reflections
`signReflect b`. -/
theorem swQuad_signReflect (k₁ k₂ k₃ k₄ lam : ℝ) (b : Fin 3 → Bool) (z : Phase3) (i : Fin 3) :
    swQuad i k₁ (swCoupling k₂ k₃ k₄ i) lam (hamSWMu k₁ k₂ k₃ k₄ lam) (signReflect b z) =
      swQuad i k₁ (swCoupling k₂ k₃ k₄ i) lam (hamSWMu k₁ k₂ k₃ k₄ lam) z := by
  have hnorm1 : ‖(signReflect b z).1‖ ^ 2 = ‖z.1‖ ^ 2 := signReflect_norm_sq_fst b z
  have hnorm2 : ‖(signReflect b z).2‖ ^ 2 = ‖z.2‖ ^ 2 := signReflect_norm_sq_snd b z
  have hsq1 : ∀ m : Fin 3, (signReflect b z).1 m ^ 2 = z.1 m ^ 2 := fun m ↦ by
    rw [signReflect_fst, mul_pow, signCoord_sq, one_mul]
  have hHμ : hamSWMu k₁ k₂ k₃ k₄ lam (signReflect b z) = hamSWMu k₁ k₂ k₃ k₄ lam z := by
    simp only [hamSWMu_apply, swMu_apply, hamSW_apply, hnorm1, hnorm2, hsq1]
  have hp : (signReflect b z).2 i ^ 2 = z.2 i ^ 2 := by
    rw [signReflect_snd, mul_pow, signCoord_sq, one_mul]
  simp only [swQuad_apply, hsq1 i, hp, hHμ]

private lemma exists_pos_eps_ball (lam : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ 0 < 1 - 3 * lam * ε ^ 2 := by
  refine ⟨(2 * Real.sqrt (max lam 1))⁻¹, by positivity, ?_⟩
  have hm_pos : 0 < max lam 1 := lt_of_lt_of_le zero_lt_one (le_max_right lam 1)
  have hsq : ((2 * Real.sqrt (max lam 1))⁻¹) ^ 2 = (4 * max lam 1)⁻¹ := by
    rw [inv_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring
  rw [hsq]
  have hle : lam * (4 * max lam 1)⁻¹ ≤ 1 / 4 := by
    calc lam * (4 * max lam 1)⁻¹ ≤ max lam 1 * (4 * max lam 1)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left lam 1) (by positivity)
      _ = 1 / 4 := by field_simp
  linarith

private lemma swQuadVec_det_pos_octant (k₁ k₂ k₃ k₄ lam ε : ℝ) (hε : 0 < ε)
    (hball : 0 < 1 - 3 * lam * ε ^ 2) :
    let F₀ : Phase3 → Fin 3 → ℝ := fun z i ↦
      swQuad i k₁ (swCoupling k₂ k₃ k₄ i) lam (hamSWMu k₁ k₂ k₃ k₄ lam) z
    let z₀ : Phase3 := (!₂[ε, ε, ε], !₂[1, 1, 1])
    let w : Fin 3 → Phase3 := fun j ↦ (0, e3 j)
    z₀ ∈ swOctant lam (fun _ ↦ true) ∧
      Matrix.det (fun i j ↦ fderiv ℝ F₀ z₀ (w j) i) = 8 / (1 - 3 * lam * ε ^ 2) := by
  intro F₀ z₀ w
  have hnorm : ‖z₀.1‖ ^ 2 = 3 * ε ^ 2 := norm_sq_diag_e3 ε
  have hz₀_oct : z₀ ∈ swOctant lam (fun _ ↦ true) := by
    rw [mem_swOctant_iff]; refine ⟨fun i ↦ ?_, by rw [hnorm]; linarith⟩
    fin_cases i <;> simpa [z₀] using hε
  refine ⟨hz₀_oct, ?_⟩
  have hz₀_dom : z₀ ∈ swDomain lam := swOctant_subset_swDomain lam _ hz₀_oct
  have hHμ := hasFDerivAt_hamSWMu k₁ k₂ k₃ k₄ lam hz₀_dom
  have hQi : ∀ i : Fin 3, DifferentiableAt ℝ (fun z ↦ F₀ z i) z₀ := fun i ↦
    (hasFDerivAt_swQuad i k₁ (swCoupling k₂ k₃ k₄ i) lam
      (swDomain_coord_ne_zero hz₀_dom i) hHμ).differentiableAt
  have hμ_val : swMu lam z₀ = (1 - 3 * lam * ε ^ 2)⁻¹ := by rw [swMu_apply, hnorm]; ring_nf
  have hentry : ∀ i j : Fin 3, fderiv ℝ F₀ z₀ (w j) i =
      2 * (if i = j then 1 else 0) + 2 * lam * ε ^ 2 * (1 - 3 * lam * ε ^ 2)⁻¹ := fun i j ↦ by
    rw [fderiv_pi hQi, ContinuousLinearMap.pi_apply,
      (hasFDerivAt_swQuad i k₁ (swCoupling k₂ k₃ k₄ i) lam
        (swDomain_coord_ne_zero hz₀_dom i) hHμ).fderiv]
    have hq_i : z₀.1 i = ε := by fin_cases i <;> rfl
    have hp_i : z₀.2 i = 1 := by fin_cases i <;> rfl
    have hp_j : z₀.2 j = 1 := by fin_cases j <;> rfl
    have heij : ⟪e3 i, e3 j⟫ = if i = j then 1 else 0 := by rw [inner_e3_left, e3_apply]
    have hzp : ⟪z₀.2, e3 j⟫ = 1 := by rw [inner_e3_right, hp_j]
    simp only [w, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_right,
      zero_add, inner_add_left, inner_smul_left, conj_trivial, heij, hq_i, hp_i, hzp, hμ_val]
    ring
  have hmat : (fun i j : Fin 3 ↦ fderiv ℝ F₀ z₀ (w j) i) = Matrix.of fun i j : Fin 3 ↦
      2 * (if i = j then 1 else 0) + 2 * lam * ε ^ 2 * (1 - 3 * lam * ε ^ 2)⁻¹ :=
    funext fun i ↦ funext fun j ↦ hentry i j
  rw [hmat, Matrix.det_fin_three]
  simp only [Matrix.of_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq]
  have hden : 1 - lam * ε ^ 2 * 3 ≠ 0 := by linarith
  field_simp [hden, hball.ne']; ring

/-- Exterior product `dK_{1λ} ∧ dK_{2λ} ∧ dK_{3λ}` does not vanish on `swDomain lam`. -/
theorem wedge_swQuad_ne_zero (k₁ k₂ k₃ k₄ lam : ℝ) :
    Dynamics.wedgeOneForms 3 (fun i : Fin 3 ↦
      TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Phase3)
        (fun z : swDomain lam ↦
          swQuad i k₁ (swCoupling k₂ k₃ k₄ i) lam (hamSWMu k₁ k₂ k₃ k₄ lam) z.1))) ≠ 0 := by
  obtain ⟨ε, hε, hball⟩ := exists_pos_eps_ball lam
  obtain ⟨hz₀_oct, hdet⟩ := swQuadVec_det_pos_octant k₁ k₂ k₃ k₄ lam ε hε hball
  let F₀ : Phase3 → Fin 3 → ℝ := fun z i ↦
    swQuad i k₁ (swCoupling k₂ k₃ k₄ i) lam (hamSWMu k₁ k₂ k₃ k₄ lam) z
  let z₀ : Phase3 := (!₂[ε, ε, ε], !₂[1, 1, 1])
  have hz₀_dom : z₀ ∈ swDomain lam := swOctant_subset_swDomain lam _ hz₀_oct
  have hF₀_diff : DifferentiableAt ℝ F₀ z₀ :=
    ((contDiffOn_swQuadVec k₁ k₂ k₃ k₄ lam).differentiableOn (by simp) z₀
      hz₀_dom).differentiableAt ((swDomain lam).isOpen.mem_nhds hz₀_dom)
  have hne := wedgeOneForms_ne_zero_of_exists_det_ne_zero (Ω := swDomain lam) (F₀ := F₀)
    ⟨z₀, hz₀_dom⟩ (fun j ↦ (0, e3 j)) hF₀_diff
    (by rw [hdet]; exact div_ne_zero (by norm_num) hball.ne')
  exact fun hzero ↦ hne (congrFun hzero ⟨z₀, hz₀_dom⟩)

/-- `(K_{1λ}, K_{2λ}, K_{3λ})` forms a completely integrable system on `swDomain lam`. -/
theorem isIntegrableSystem_swQuad (k₁ k₂ k₃ k₄ lam : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 (swDomain lam)).IsIntegrableSystem
      (swInvolutiveIntegrals k₁ k₂ k₃ k₄ lam) := by
  let F₀ : Phase3 → Fin 3 → ℝ := fun z i ↦
    swQuad i k₁ (swCoupling k₂ k₃ k₄ i) lam (hamSWMu k₁ k₂ k₃ k₄ lam) z
  have hF₀_eq : ∀ z : swDomain lam, swInvolutiveIntegrals k₁ k₂ k₃ k₄ lam z = F₀ z.1 := fun z ↦
    funext fun i ↦ swInvolutiveIntegrals_apply k₁ k₂ k₃ k₄ lam z i
  refine {
    contMDiff := by
      rw [funext hF₀_eq]; exact contMDiff_on_open (contDiffOn_swQuadVec k₁ k₂ k₃ k₄ lam)
    poissonBracket_eq_zero := fun i j z ↦ by
      have hcomp (m : Fin 3) :
          (fun y : swDomain lam ↦ swInvolutiveIntegrals k₁ k₂ k₃ k₄ lam y m) =
          Set.domRestrict (swDomain lam)
            (swQuad m k₁ (swCoupling k₂ k₃ k₄ m) lam (hamSWMu k₁ k₂ k₃ k₄ lam)) :=
        funext fun y ↦ swInvolutiveIntegrals_apply k₁ k₂ k₃ k₄ lam y m
      rw [hcomp i, hcomp j]; exact poissonBracket_swQuad k₁ k₂ k₃ k₄ lam i j z
    dense_setOf_isRegularPoint := by
      obtain ⟨ε, hε, hball⟩ := exists_pos_eps_ball lam
      obtain ⟨hz₀_oct, hdet⟩ := swQuadVec_det_pos_octant k₁ k₂ k₃ k₄ lam ε hε hball
      refine Dynamics.dense_setOf_isRegularPoint_of_analytic (swDomain lam) F₀
        (contDiffOn_swQuadVec k₁ k₂ k₃ k₄ lam) (swInvolutiveIntegrals k₁ k₂ k₃ k₄ lam)
        hF₀_eq (fun j ↦ (0, e3 j)) (swOctant lam) (isOpen_swOctant lam)
        (isPreconnected_swOctant lam) (swOctant_subset_swDomain lam)
        (swDomain_subset_iUnion_swOctant lam) ?_
      exact signReflect_fderiv_det_ne_zero (Ω := swDomain lam)
        (P := fun q : E3 ↦ 0 < 1 - lam * ‖q‖ ^ 2) F₀ (contDiffOn_swQuadVec k₁ k₂ k₃ k₄ lam)
        (swOctant_subset_swDomain lam)
        (fun b z hz ↦ by rw [signReflect_norm_sq_fst]; exact (mem_octantPhaseSet_iff.mp hz).2)
        (fun _ _ ↦ 1) (fun _ _ ↦ one_ne_zero)
        (fun b z i ↦ by rw [one_mul]; exact swQuad_signReflect k₁ k₂ k₃ k₄ lam b z i)
        (fun j ↦ (0, e3 j)) (fun b j ↦ signCoord b j) signReflect_snd_e3 signCoord_ne_zero
        hz₀_oct (by rw [hdet]; exact div_ne_zero (by norm_num) hball.ne')
    two_mul_card_eq_finrank := by simp
  }

end QuadIntegrals

/-! ### Second set of three `λ`-independent angular-momentum integrals (Eq. (17)) -/

section AngularIntegrals

/-- First `λ`-independent angular-momentum integral `K_{J1}`. -/
def swKJ1 (k₃ k₄ : ℝ) (z : Phase3) : ℝ := kj1 k₃ k₄ z

/-- Bridge between `swKJ1` and the shared observable `kj1`. -/
@[simp, grind =]
theorem swKJ1_eq_kj1 (k₃ k₄ : ℝ) (z : Phase3) : swKJ1 k₃ k₄ z = kj1 k₃ k₄ z := by rfl

/-- Explicit coordinate formula for `swKJ1`. -/
theorem swKJ1_def (k₃ k₄ : ℝ) (z : Phase3) :
    swKJ1 k₃ k₄ z = (z.1 1 * z.2 2 - z.1 2 * z.2 1) ^ 2 +
      2 * k₃ * (z.1 2 / z.1 1) ^ 2 + 2 * k₄ * (z.1 1 / z.1 2) ^ 2 := by
  rw [swKJ1_eq_kj1, kj1_def]

/-- `swKJ1` expressed as `centrifugalAng 1 2 k₃ k₄`. -/
theorem swKJ1_eq_centrifugalAng (k₃ k₄ : ℝ) : swKJ1 k₃ k₄ = centrifugalAng 1 2 k₃ k₄ :=
  funext (kj1_eq_centrifugalAng k₃ k₄)

/-- Second `λ`-independent angular-momentum integral `K_{J2}`. -/
def swKJ2 (k₂ k₄ : ℝ) (z : Phase3) : ℝ := kj2 k₂ k₄ z

/-- Bridge between `swKJ2` and the shared observable `kj2`. -/
@[simp, grind =]
theorem swKJ2_eq_kj2 (k₂ k₄ : ℝ) (z : Phase3) : swKJ2 k₂ k₄ z = kj2 k₂ k₄ z := by rfl

/-- Explicit coordinate formula for `swKJ2`. -/
theorem swKJ2_def (k₂ k₄ : ℝ) (z : Phase3) :
    swKJ2 k₂ k₄ z = (z.1 2 * z.2 0 - z.1 0 * z.2 2) ^ 2 +
      2 * k₂ * (z.1 2 / z.1 0) ^ 2 + 2 * k₄ * (z.1 0 / z.1 2) ^ 2 := by
  rw [swKJ2_eq_kj2, kj2_def]

/-- `swKJ2` expressed as `centrifugalAng 0 2 k₂ k₄`. -/
theorem swKJ2_eq_centrifugalAng (k₂ k₄ : ℝ) : swKJ2 k₂ k₄ = centrifugalAng 0 2 k₂ k₄ :=
  funext (kj2_eq_centrifugalAng k₂ k₄)

/-- Third `λ`-independent angular-momentum integral `K_{J3}`. -/
def swKJ3 (k₂ k₃ : ℝ) (z : Phase3) : ℝ := kj3 k₂ k₃ z

/-- Bridge between `swKJ3` and the shared observable `kj3`. -/
@[simp, grind =]
theorem swKJ3_eq_kj3 (k₂ k₃ : ℝ) (z : Phase3) : swKJ3 k₂ k₃ z = kj3 k₂ k₃ z := by rfl

/-- Explicit coordinate formula for `swKJ3`. -/
theorem swKJ3_def (k₂ k₃ : ℝ) (z : Phase3) :
    swKJ3 k₂ k₃ z = (z.1 0 * z.2 1 - z.1 1 * z.2 0) ^ 2 +
      2 * k₂ * (z.1 1 / z.1 0) ^ 2 + 2 * k₃ * (z.1 0 / z.1 1) ^ 2 := by
  rw [swKJ3_eq_kj3, kj3_def]

/-- `swKJ3` expressed as `centrifugalAng 0 1 k₂ k₃`. -/
theorem swKJ3_eq_centrifugalAng (k₂ k₃ : ℝ) : swKJ3 k₂ k₃ = centrifugalAng 0 1 k₂ k₃ :=
  funext (kj3_eq_centrifugalAng k₂ k₃)

/-- Real-analyticity (`C^ω`) of `centrifugalAng a b c_a c_b` on `swDomain lam`. -/
theorem contDiffOn_centrifugalAng_swDomain (a b : Fin 3) (c_a c_b lam : ℝ) :
    ContDiffOn ℝ ω (centrifugalAng a b c_a c_b) (swDomain lam) :=
  contDiffOn_centrifugalAng a b c_a c_b
    (fun _ hz ↦ swDomain_coord_ne_zero hz a) (fun _ hz ↦ swDomain_coord_ne_zero hz b)

private lemma isFirstIntegral_centrifugalAng_sw (k₁ k₂ k₃ k₄ lam : ℝ) (i j : Fin 3) :
    (Dynamics.stdSymplecticFormOn E3 (swDomain lam)).IsFirstIntegral
      (hamSWMuOn k₁ k₂ k₃ k₄ lam)
      (Set.domRestrict (swDomain lam)
        (centrifugalAng i j (swCoupling k₂ k₃ k₄ i) (swCoupling k₂ k₃ k₄ j))) := by
  rw [TauCeti.SmoothTwoForm.isFirstIntegral_iff]
  intro z
  have hz : z.1 ∈ swDomain lam := z.2
  have hzi : z.1.1 i ≠ 0 := swDomain_coord_ne_zero hz i
  have hzj : z.1.1 j ≠ 0 := swDomain_coord_ne_zero hz j
  have hAng := hasFDerivAt_centrifugalAng i j (swCoupling k₂ k₃ k₄ i) (swCoupling k₂ k₃ k₄ j)
    hzi hzj
  have hHμ := hasFDerivAt_hamSWMu k₁ k₂ k₃ k₄ lam hz
  change (Dynamics.stdSymplecticFormOn E3 (swDomain lam)).poissonBracket
    (Set.domRestrict (swDomain lam)
      (centrifugalAng i j (swCoupling k₂ k₃ k₄ i) (swCoupling k₂ k₃ k₄ j)))
    (Set.domRestrict (swDomain lam) (hamSWMu k₁ k₂ k₃ k₄ lam)) z = 0
  rw [stdSymplecticFormOn_poissonBracket_eq hAng.differentiableAt hHμ.differentiableAt,
    TauCeti.stdSymplecticForm_poissonBracket hAng hHμ]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    inner_e3_left, hamSWGradQ_apply]
  field_simp [hzi, hzj]
  ring

/-- First angular-momentum observable `K_{J1}` is a first integral of `H_μ` on `swDomain lam`. -/
theorem isFirstIntegral_swKJ1 (k₁ k₂ k₃ k₄ lam : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 (swDomain lam)).IsFirstIntegral
      (hamSWMuOn k₁ k₂ k₃ k₄ lam) (Set.domRestrict (swDomain lam) (swKJ1 k₃ k₄)) := by
  simpa [swKJ1_eq_centrifugalAng] using isFirstIntegral_centrifugalAng_sw k₁ k₂ k₃ k₄ lam 1 2

/-- Second angular-momentum observable `K_{J2}` is a first integral of `H_μ` on `swDomain lam`. -/
theorem isFirstIntegral_swKJ2 (k₁ k₂ k₃ k₄ lam : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 (swDomain lam)).IsFirstIntegral
      (hamSWMuOn k₁ k₂ k₃ k₄ lam) (Set.domRestrict (swDomain lam) (swKJ2 k₂ k₄)) := by
  simpa [swKJ2_eq_centrifugalAng] using isFirstIntegral_centrifugalAng_sw k₁ k₂ k₃ k₄ lam 0 2

/-- Third angular-momentum observable `K_{J3}` is a first integral of `H_μ` on `swDomain lam`. -/
theorem isFirstIntegral_swKJ3 (k₁ k₂ k₃ k₄ lam : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 (swDomain lam)).IsFirstIntegral
      (hamSWMuOn k₁ k₂ k₃ k₄ lam) (Set.domRestrict (swDomain lam) (swKJ3 k₂ k₃)) := by
  simpa [swKJ3_eq_centrifugalAng] using isFirstIntegral_centrifugalAng_sw k₁ k₂ k₃ k₄ lam 0 1

/-- Exterior product `dK_{J1} ∧ dK_{J2} ∧ dK_{J3}` does not vanish on `swDomain lam`. -/
theorem wedge_swKJ_ne_zero (k₂ k₃ k₄ lam : ℝ) :
    let G : swDomain lam → Fin 3 → ℝ := fun z i ↦
      ![swKJ1 k₃ k₄ z.1, swKJ2 k₂ k₄ z.1, swKJ3 k₂ k₃ z.1] i
    Dynamics.wedgeOneForms 3 (fun i : Fin 3 ↦
      TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Phase3) (G · i))) ≠ 0 := by
  intro G
  have hmax : 0 < max lam 1 := lt_of_lt_of_le zero_lt_one (le_max_right lam 1)
  let m : ℝ := Real.sqrt (max lam 1)
  have hm_pos : 0 < m := Real.sqrt_pos.2 hmax
  let ε₁ : ℝ := (2 * m)⁻¹; let ε₂ : ℝ := (4 * m)⁻¹
  have hε₁_pos : 0 < ε₁ := by positivity
  have hε₂_pos : 0 < ε₂ := by positivity
  have hε₂_lt : ε₂ < ε₁ := inv_strictAnti₀ (by positivity) (by linarith)
  have hball_of_le : ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → 0 < 1 - 3 * lam * ε ^ 2 := fun ε hε hle ↦ by
    have hsq1 : ε ^ 2 ≤ ε₁ ^ 2 := pow_le_pow_left₀ hε.le hle 2
    have hsq2 : ε₁ ^ 2 = (4 * max lam 1)⁻¹ := by
      simp only [ε₁, m, inv_pow, mul_pow]; rw [Real.sq_sqrt hmax.le]; norm_num
    have hle' : lam * ε ^ 2 ≤ 1 / 4 := calc
      lam * ε ^ 2 ≤ max lam 1 * ε ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left lam 1) (sq_nonneg _)
      _ ≤ max lam 1 * ε₁ ^ 2 := mul_le_mul_of_nonneg_left hsq1 hmax.le
      _ = 1 / 4 := by rw [hsq2]; field_simp
    linarith
  have hε_choice : ∃ ε : ℝ, 0 < ε ∧ 0 < 1 - 3 * lam * ε ^ 2 ∧ ε ^ 2 + (k₄ - 2 * k₃ + k₂) ≠ 0 := by
    by_cases h1 : ε₁ ^ 2 + (k₄ - 2 * k₃ + k₂) = 0
    · refine ⟨ε₂, hε₂_pos, hball_of_le ε₂ hε₂_pos hε₂_lt.le, fun h2 ↦ ?_⟩
      have hsq_eq : ε₁ ^ 2 = ε₂ ^ 2 := by linarith
      nlinarith
    · exact ⟨ε₁, hε₁_pos, hball_of_le ε₁ hε₁_pos le_rfl, h1⟩
  obtain ⟨ε, hε, hball, hpoly⟩ := hε_choice
  let G₀ : Phase3 → Fin 3 → ℝ := fun z i ↦ ![swKJ1 k₃ k₄ z, swKJ2 k₂ k₄ z, swKJ3 k₂ k₃ z] i
  let z₀ : Phase3 := (!₂[ε, ε, ε], !₂[1, 2, 3])
  let w : Fin 3 → Phase3 := ![(e3 0, 0), (0, e3 0), (0, e3 1)]
  have hz₀_dom : z₀ ∈ swDomain lam := by
    rw [mem_swDomain_iff]
    exact ⟨by simp [z₀, hε.ne'], by simp [z₀, hε.ne'], by simp [z₀, hε.ne'],
      by rw [norm_sq_diag_e3]; linarith⟩
  have hG₀_cd : ContDiffOn ℝ ω G₀ (swDomain lam) := by
    rw [contDiffOn_pi]; intro i; fin_cases i
    · change ContDiffOn ℝ ω (swKJ1 k₃ k₄) _
      rw [swKJ1_eq_centrifugalAng]; exact contDiffOn_centrifugalAng_swDomain 1 2 k₃ k₄ lam
    · change ContDiffOn ℝ ω (swKJ2 k₂ k₄) _
      rw [swKJ2_eq_centrifugalAng]; exact contDiffOn_centrifugalAng_swDomain 0 2 k₂ k₄ lam
    · change ContDiffOn ℝ ω (swKJ3 k₂ k₃) _
      rw [swKJ3_eq_centrifugalAng]; exact contDiffOn_centrifugalAng_swDomain 0 1 k₂ k₃ lam
  have hG₀_diff : DifferentiableAt ℝ G₀ z₀ :=
    (hG₀_cd.differentiableOn (by simp) z₀ hz₀_dom).differentiableAt
      ((swDomain lam).isOpen.mem_nhds hz₀_dom)
  have hcomp_diff : ∀ i : Fin 3, DifferentiableAt ℝ (fun z ↦ G₀ z i) z₀ := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).differentiableAt.comp
      z₀ hG₀_diff
  have hzε : ∀ i : Fin 3, z₀.1 i ≠ 0 := fun i ↦ swDomain_coord_ne_zero hz₀_dom i
  have hd0 := hasFDerivAt_centrifugalAng 1 2 k₃ k₄ (hzε 1) (hzε 2)
  have hd1 := hasFDerivAt_centrifugalAng 0 2 k₂ k₄ (hzε 0) (hzε 2)
  have hd2 := hasFDerivAt_centrifugalAng 0 1 k₂ k₃ (hzε 0) (hzε 1)
  have hmat : (fun i j : Fin 3 ↦ fderiv ℝ G₀ z₀ (w j) i) =
      Matrix.of ![![0, 0, -2 * ε ^ 2], ![12 * ε + 4 * (k₄ - k₂) / ε, -4 * ε ^ 2, 0],
        ![4 * ε + 4 * (k₃ - k₂) / ε, -2 * ε ^ 2, 2 * ε ^ 2]] := by
    ext i j
    rw [fderiv_pi hcomp_diff, ContinuousLinearMap.pi_apply]
    fin_cases i
    · change fderiv ℝ (swKJ1 k₃ k₄) z₀ (w j) = _
      rw [swKJ1_eq_centrifugalAng, hd0.fderiv]
      fin_cases j <;> simp [w, z₀, e3_apply, orthonormal_e3.1]; ring
    · change fderiv ℝ (swKJ2 k₂ k₄) z₀ (w j) = _
      rw [swKJ2_eq_centrifugalAng, hd1.fderiv]
      fin_cases j <;> simp [w, z₀, e3_apply, orthonormal_e3.1] <;> · field_simp [hε.ne']; ring
    · change fderiv ℝ (swKJ3 k₂ k₃) z₀ (w j) = _
      rw [swKJ3_eq_centrifugalAng, hd2.fderiv]
      fin_cases j <;> simp [w, z₀, e3_apply, orthonormal_e3.1] <;> · field_simp [hε.ne']; ring
  have hdet : Matrix.det (fun i j : Fin 3 ↦ fderiv ℝ G₀ z₀ (w j) i) =
      16 * ε ^ 3 * (ε ^ 2 + (k₄ - 2 * k₃ + k₂)) := by
    rw [hmat, Matrix.det_fin_three]; simp; field_simp [hε.ne']; ring
  have hne := wedgeOneForms_ne_zero_of_exists_det_ne_zero (Ω := swDomain lam) (F₀ := G₀)
    ⟨z₀, hz₀_dom⟩ w hG₀_diff
    (by rw [hdet]; exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hε.ne')) hpoly)
  exact fun hzero ↦ hne (congrFun hzero ⟨z₀, hz₀_dom⟩)

end AngularIntegrals

/-! ### Counterexamples to the verbatim Equation (16) source misprint -/

section SourceErratum

/-- Verbatim second `λ`-dependent integral containing the misprinted centrifugal barrier term
`k₂ / x²` in place of `k₃ / y²`. -/
def swK2LamSourceVerbatim (k₁ k₂ lam : ℝ) (Hμ : Phase3 → ℝ) (z : Phase3) : ℝ :=
  z.2 1 ^ 2 + 2 * (k₁ * z.1 1 ^ 2 + k₂ / z.1 0 ^ 2) + 2 * lam * z.1 1 ^ 2 * Hμ z

/-- Evaluation lemma for `swK2LamSourceVerbatim`. -/
theorem swK2LamSourceVerbatim_apply (k₁ k₂ lam : ℝ) (Hμ : Phase3 → ℝ) (z : Phase3) :
    swK2LamSourceVerbatim k₁ k₂ lam Hμ z =
      z.2 1 ^ 2 + 2 * (k₁ * z.1 1 ^ 2 + k₂ / z.1 0 ^ 2) + 2 * lam * z.1 1 ^ 2 * Hμ z := by
  rfl

private theorem hasFDerivAt_swK2LamSourceVerbatim (k₁ k₂ k₃ lam : ℝ) {Hμ : Phase3 → ℝ}
    {Hμq Hμp : E3} {z : Phase3} (hz0 : z.1 0 ≠ 0) (hz1 : z.1 1 ≠ 0)
    (hHμ : HasFDerivAt Hμ ((innerSL ℝ Hμq).coprod (innerSL ℝ Hμp)) z) :
    HasFDerivAt (swK2LamSourceVerbatim k₁ k₂ lam Hμ)
      ((innerSL ℝ (((4 * k₁ * z.1 1 - 4 * k₃ / z.1 1 ^ 3 + 4 * lam * z.1 1 * Hμ z) • e3 1 +
            (2 * lam * z.1 1 ^ 2) • Hμq) +
          ((-4 * k₂ / z.1 0 ^ 3) • e3 0 + (4 * k₃ / z.1 1 ^ 3) • e3 1))).coprod
        (innerSL ℝ ((2 * z.2 1) • e3 1 + (2 * lam * z.1 1 ^ 2) • Hμp))) z := by
  have heq : swK2LamSourceVerbatim k₁ k₂ lam Hμ =
      fun y ↦ swQuad 1 k₁ k₃ lam Hμ y +
        ((2 * k₂) / y.1 0 ^ 2 - (2 * k₃) / y.1 1 ^ 2) := by
    ext y; rw [swK2LamSourceVerbatim_apply, swQuad_apply]; ring
  rw [heq]
  have hQ := hasFDerivAt_swQuad 1 k₁ k₃ lam hz1 hHμ
  have hΔ := (hasFDerivAt_const_div_qSq (2 * k₂) 0 hz0).sub
    (hasFDerivAt_const_div_qSq (2 * k₃) 1 hz1)
  refine (hQ.add hΔ).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [add_apply, sub_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    inner_zero_left, add_zero, inner_add_left, inner_smul_left, conj_trivial]
  ring

private theorem swK2LamSourceVerbatim_counterexample_gen (k₁ k₂ k₃ k₄ lam : ℝ)
    (hz₀ : (!₂[1, 1, 1], !₂[1, 0, 0]) ∈ swDomain lam)
    (hk23 : k₂ ≠ k₃) (hk2 : k₂ ≠ 0) (hlam : 1 - 2 * lam ≠ 0) :
    let Hμ₀ := hamSWMu k₁ k₂ k₃ k₄ lam
    let z₀ : Phase3 := (!₂[1, 1, 1], !₂[1, 0, 0])
    swK1Lam k₁ k₂ lam Hμ₀ z₀ + swK2LamSourceVerbatim k₁ k₂ lam Hμ₀ z₀ +
        swK3Lam k₁ k₄ lam Hμ₀ z₀ ≠ 2 * Hμ₀ z₀ ∧
      (Dynamics.stdSymplecticFormOn E3 (swDomain lam)).poissonBracket
          (Set.domRestrict (swDomain lam) (swK2LamSourceVerbatim k₁ k₂ lam Hμ₀))
          (hamSWMuOn k₁ k₂ k₃ k₄ lam) ⟨z₀, hz₀⟩ ≠ 0 ∧
      (Dynamics.stdSymplecticFormOn E3 (swDomain lam)).poissonBracket
          (Set.domRestrict (swDomain lam) (swK1Lam k₁ k₂ lam Hμ₀))
          (Set.domRestrict (swDomain lam) (swK2LamSourceVerbatim k₁ k₂ lam Hμ₀))
          ⟨z₀, hz₀⟩ ≠ 0 := by
  intro Hμ₀ z₀
  have hnorm1 : ‖z₀.1‖ ^ 2 = 3 := by simpa [z₀] using norm_sq_diag_e3 1
  have hden : 1 - 3 * lam ≠ 0 := by
    have hpos := swDomain_one_sub_pos hz₀; rw [hnorm1] at hpos; linarith
  have hμ₀ : swMu lam z₀ = (1 - 3 * lam)⁻¹ := by rw [swMu_apply, hnorm1]; ring_nf
  have hHμ := hasFDerivAt_hamSWMu k₁ k₂ k₃ k₄ lam hz₀
  have hK1 := hasFDerivAt_swQuad 0 k₁ k₂ lam (swDomain_coord_ne_zero hz₀ 0) hHμ
  have hK2 := hasFDerivAt_swQuad 1 k₁ k₃ lam (swDomain_coord_ne_zero hz₀ 1) hHμ
  have hK2v := hasFDerivAt_swK2LamSourceVerbatim k₁ k₂ k₃ lam
    (swDomain_coord_ne_zero hz₀ 0) (swDomain_coord_ne_zero hz₀ 1) hHμ
  have hK2_H : (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (swQuad 1 k₁ k₃ lam Hμ₀) Hμ₀ z₀ = 0 := by
    rw [← stdSymplecticFormOn_poissonBracket_eq (Ω := swDomain lam) (z := ⟨z₀, hz₀⟩)
      hK2.differentiableAt hHμ.differentiableAt]
    exact (TauCeti.SmoothTwoForm.isFirstIntegral_iff.1
      (isFirstIntegral_swQuad k₁ k₂ k₃ k₄ lam 1)) ⟨z₀, hz₀⟩
  have hK1_K2 : (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (swQuad 0 k₁ k₂ lam Hμ₀) (swQuad 1 k₁ k₃ lam Hμ₀) z₀ = 0 := by
    rw [← stdSymplecticFormOn_poissonBracket_eq (Ω := swDomain lam) (z := ⟨z₀, hz₀⟩)
      hK1.differentiableAt hK2.differentiableAt]
    exact poissonBracket_swQuad k₁ k₂ k₃ k₄ lam 0 1 ⟨z₀, hz₀⟩
  rw [TauCeti.stdSymplecticForm_poissonBracket hK2 hHμ] at hK2_H
  rw [TauCeti.stdSymplecticForm_poissonBracket hK1 hK2] at hK1_K2
  refine ⟨?_, ?_, ?_⟩
  · have hsum := swK1Lam_add_swK2Lam_add_swK3Lam k₁ k₂ k₃ k₄ lam hz₀
    have hdiff : swK2LamSourceVerbatim k₁ k₂ lam Hμ₀ z₀ - swK2Lam k₁ k₃ lam Hμ₀ z₀ =
        2 * (k₂ - k₃) := by
      simp only [swK2LamSourceVerbatim_apply, swK2Lam_apply, swQuad_apply, z₀]; norm_num; ring
    intro heq; apply hk23; linarith
  · change (Dynamics.stdSymplecticFormOn E3 (swDomain lam)).poissonBracket
      (Set.domRestrict (swDomain lam) (swK2LamSourceVerbatim k₁ k₂ lam Hμ₀))
      (Set.domRestrict (swDomain lam) Hμ₀) ⟨z₀, hz₀⟩ ≠ 0
    rw [stdSymplecticFormOn_poissonBracket_eq hK2v.differentiableAt hHμ.differentiableAt,
      TauCeti.stdSymplecticForm_poissonBracket hK2v hHμ, inner_add_left]
    have hΔ : ⟪(-4 * k₂ / z₀.1 0 ^ 3) • e3 0 + (4 * k₃ / z₀.1 1 ^ 3) • e3 1,
        swMu lam z₀ • z₀.2⟫ = -4 * k₂ * (1 - 3 * lam)⁻¹ := by
      rw [hμ₀]; simp only [inner_add_left, inner_smul_left, inner_smul_right, conj_trivial,
        inner_e3_left, z₀]; norm_num; ring
    have hne : -4 * k₂ * (1 - 3 * lam)⁻¹ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hk2) (inv_ne_zero hden)
    intro h0; exact hne (by linarith)
  · rw [swK1Lam_def, stdSymplecticFormOn_poissonBracket_eq hK1.differentiableAt
        hK2v.differentiableAt, TauCeti.stdSymplecticForm_poissonBracket hK1 hK2v]
    have hsplit := inner_add_right (𝕜 := ℝ)
      ((2 * z₀.2 0) • e3 0 + (2 * lam * z₀.1 0 ^ 2) • (swMu lam z₀ • z₀.2))
      ((4 * k₁ * z₀.1 1 - 4 * k₃ / z₀.1 1 ^ 3 + 4 * lam * z₀.1 1 * Hμ₀ z₀) • e3 1 +
        (2 * lam * z₀.1 1 ^ 2) • (swMu lam z₀ • hamSWGradQ k₁ k₂ k₃ k₄ z₀ +
          hamSW k₁ k₂ k₃ k₄ z₀ • (2 * lam * swMu lam z₀ ^ 2) • z₀.1))
      ((-4 * k₂ / z₀.1 0 ^ 3) • e3 0 + (4 * k₃ / z₀.1 1 ^ 3) • e3 1)
    rw [hsplit]
    have hΔ : ⟪(2 * z₀.2 0) • e3 0 + (2 * lam * z₀.1 0 ^ 2) • (swMu lam z₀ • z₀.2),
        (-4 * k₂ / z₀.1 0 ^ 3) • e3 0 + (4 * k₃ / z₀.1 1 ^ 3) • e3 1⟫ =
        -8 * k₂ * (1 - 2 * lam) / (1 - 3 * lam) := by
      rw [hμ₀]; simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, inner_e3_right, e3_apply, z₀]
      have hden' : 1 - lam * 3 ≠ 0 := fun h ↦ hden (by linarith)
      norm_num; field_simp [hden, hden']; ring
    have hne : -8 * k₂ * (1 - 2 * lam) / (1 - 3 * lam) ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hk2) hlam) hden
    intro h0; exact hne (by linarith)

/-- Explicit counterexample at `(k₁, k₂, k₃, k₄, λ) = (0, 1, 0, 0, 0)` and
`z₀ = ((1, 1, 1), (1, 0, 0)) ∈ swDomain 0` showing that `swK2LamSourceVerbatim` violates the
energy sum `K_{1λ} + K_{2λ} + K_{3λ} = 2 H_μ` (`5 ≠ 3`), fails to Poisson-commute with `H_μ`
(`-4 ≠ 0`), and fails to Poisson-commute with `K_{1λ}` (`8 ≠ 0`). -/
theorem swK2LamSourceVerbatim_counterexample_at
    (hz₀ : (!₂[1, 1, 1], !₂[1, 0, 0]) ∈ swDomain 0) :
    let Hμ₀ := hamSWMu 0 1 0 0 0
    let z₀ : Phase3 := (!₂[1, 1, 1], !₂[1, 0, 0])
    swK1Lam 0 1 0 Hμ₀ z₀ + swK2LamSourceVerbatim 0 1 0 Hμ₀ z₀ + swK3Lam 0 0 0 Hμ₀ z₀ ≠
        2 * Hμ₀ z₀ ∧
      (Dynamics.stdSymplecticFormOn E3 (swDomain 0)).poissonBracket
          (Set.domRestrict (swDomain 0) (swK2LamSourceVerbatim 0 1 0 Hμ₀))
          (hamSWMuOn 0 1 0 0 0) ⟨z₀, hz₀⟩ ≠ 0 ∧
      (Dynamics.stdSymplecticFormOn E3 (swDomain 0)).poissonBracket
          (Set.domRestrict (swDomain 0) (swK1Lam 0 1 0 Hμ₀))
          (Set.domRestrict (swDomain 0) (swK2LamSourceVerbatim 0 1 0 Hμ₀)) ⟨z₀, hz₀⟩ ≠ 0 :=
  swK2LamSourceVerbatim_counterexample_gen 0 1 0 0 0 hz₀ (by norm_num) (by norm_num) (by norm_num)

/-- Existential form of `swK2LamSourceVerbatim_counterexample_at`. -/
theorem swK2LamSourceVerbatim_counterexample :
    let Hμ₀ := hamSWMu 0 1 0 0 0
    let z₀ : Phase3 := (!₂[1, 1, 1], !₂[1, 0, 0])
    ∃ hz₀ : z₀ ∈ swDomain 0,
      swK1Lam 0 1 0 Hμ₀ z₀ + swK2LamSourceVerbatim 0 1 0 Hμ₀ z₀ + swK3Lam 0 0 0 Hμ₀ z₀ ≠
          2 * Hμ₀ z₀ ∧
        (Dynamics.stdSymplecticFormOn E3 (swDomain 0)).poissonBracket
            (Set.domRestrict (swDomain 0) (swK2LamSourceVerbatim 0 1 0 Hμ₀))
            (hamSWMuOn 0 1 0 0 0) ⟨z₀, hz₀⟩ ≠ 0 ∧
        (Dynamics.stdSymplecticFormOn E3 (swDomain 0)).poissonBracket
            (Set.domRestrict (swDomain 0) (swK1Lam 0 1 0 Hμ₀))
            (Set.domRestrict (swDomain 0) (swK2LamSourceVerbatim 0 1 0 Hμ₀)) ⟨z₀, hz₀⟩ ≠ 0 := by
  have hz₀ : (!₂[1, 1, 1], !₂[1, 0, 0]) ∈ swDomain 0 := by
    rw [mem_swDomain_iff]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  exact ⟨hz₀, swK2LamSourceVerbatim_counterexample_at hz₀⟩

/-- Strictly nondegenerate-parameter counterexample at
`(k₁, k₂, k₃, k₄, λ) = (1, 2, 1, 1, 1/4)` (all couplings strictly positive and `λ > 0`) and
`z₀ = ((1, 1, 1), (1, 0, 0)) ∈ swDomain (1/4)` showing that `swK2LamSourceVerbatim` violates
`K_{1λ} + K_{2λ} + K_{3λ} = 2 H_μ` (`62 ≠ 60`), fails to Poisson-commute with `H_μ` (`-32 ≠ 0`),
and fails to Poisson-commute with `K_{1λ}` (`32 ≠ 0`). -/
theorem swK2LamSourceVerbatim_counterexample_nondegenerate :
    let Hμ₀ := hamSWMu 1 2 1 1 (1 / 4)
    let z₀ : Phase3 := (!₂[1, 1, 1], !₂[1, 0, 0])
    ∃ hz₀ : z₀ ∈ swDomain (1 / 4),
      swK1Lam 1 2 (1 / 4) Hμ₀ z₀ + swK2LamSourceVerbatim 1 2 (1 / 4) Hμ₀ z₀ +
          swK3Lam 1 1 (1 / 4) Hμ₀ z₀ ≠ 2 * Hμ₀ z₀ ∧
        (Dynamics.stdSymplecticFormOn E3 (swDomain (1 / 4))).poissonBracket
            (Set.domRestrict (swDomain (1 / 4)) (swK2LamSourceVerbatim 1 2 (1 / 4) Hμ₀))
            (hamSWMuOn 1 2 1 1 (1 / 4)) ⟨z₀, hz₀⟩ ≠ 0 ∧
        (Dynamics.stdSymplecticFormOn E3 (swDomain (1 / 4))).poissonBracket
            (Set.domRestrict (swDomain (1 / 4)) (swK1Lam 1 2 (1 / 4) Hμ₀))
            (Set.domRestrict (swDomain (1 / 4)) (swK2LamSourceVerbatim 1 2 (1 / 4) Hμ₀))
            ⟨z₀, hz₀⟩ ≠ 0 := by
  have hz₀ : (!₂[1, 1, 1], !₂[1, 0, 0]) ∈ swDomain (1 / 4) := by
    rw [mem_swDomain_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    rw [norm_sq_diag_e3]; norm_num
  exact ⟨hz₀, swK2LamSourceVerbatim_counterexample_gen 1 2 1 1 (1 / 4) hz₀
    (by norm_num) (by norm_num) (by norm_num)⟩

end SourceErratum

end Papers.arxiv_2109_04937

end
