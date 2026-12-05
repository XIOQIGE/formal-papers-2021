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

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Euclidean Kepler-Related Hamiltonian with Nonlinear Terms

Formalization under standard Lean axioms of Section 4.1 of J. F. Carinena, M. F. Ranada, and
M. Santander, *Superintegrability of 3-dimensional Hamiltonian systems with conformally Euclidean
metrics. Oscillator-related and Kepler-related systems* (`arXiv:2109.04937v1`): the Euclidean
Kepler Hamiltonian `H_{K234}` with centrifugal nonlinear terms `k_2 / x^2 + k_3 / y^2 + k_4 / z^2`
(Eq. (38)), the angular-momentum-related quadratic integrals `(K_{J1}, K_{J2}, K_{J3})` (Eq. (39)),
the Runge–Lenz-related functions `(R_x, R_y, R_z)` and their coupled Poisson brackets (Eq. (40)),
complex observables `(M_x, M_y, M_z)` (Proposition 5), quartic first integrals
`(K_{4x}, K_{4y}, K_{4z})` (Eq. (41)), and maximal superintegrability (Proposition 6).

## Main declarations

- **Domain & Hamiltonian (Eq. (38))**: `keplerOctantDomain`, `keplerOctant`, `keplerCoeff`,
  `potK234`, `hamK234Kepler`, `hamK234KeplerOn`, `keplerHamK234GradQ`,
  `hasFDerivAt_hamK234Kepler`, `contDiffOn_hamK234Kepler`, `hamK234Kepler_signReflect`.
- **Angular-momentum integrals & Liouville integrability (Eq. (39))**:
  `isFirstIntegral_kj1_kepler`, `isFirstIntegral_kj2_kepler`, `isFirstIntegral_kj3_kepler`,
  `isFirstIntegral_kjSum_kepler`, `poissonBracket_kj1_add_kj2_kj3_kepler`,
  `wedge_kj_ne_zero_kepler`, `keplerInvolutiveIntegrals`, `isIntegrableSystem_kepler`.
- **Runge–Lenz functions & coupled brackets (Eq. (40))**: `keplerDot`, `keplerDotDiv`,
  `keplerLam`, `keplerRL`, `keplerRL_eq`, `poissonBracket_keplerRL_ham`,
  `poissonBracket_keplerDotDiv_ham`, `isFirstIntegral_keplerRL_classical`.
- **Proposition 5 & Proposition 6 (Eq. (41))**: `mKepler`, `prop5_complexPoissonBracket`,
  `prop5_complexPoissonBracket_mul_conj_zero`, `k4Kepler`, `k4Kepler_eq_normSq_mKepler`,
  `isFirstIntegral_k4Kepler`, `keplerEucLeadMatrix`, `keplerEucLeadMatrix_det_ne_zero`,
  `keplerAdditionalIntegrals`, `prop6_isMaximallySuperintegrable`.
- **Source correspondence**: Section 4.1 of `main.tex`
  (Equations (38)–(41), Propositions 5–6).
-/

public section

open Filter Function Module Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2109_04937

/-! ### 1. Domain, Octants, and Hamiltonian (Eq. (38)) -/

section DomainAndHamiltonian

private lemma contDiff_qCoord_kepler (i : Fin 3) : ContDiff ℝ ω (fun z : Phase3 ↦ z.1 i) := by
  rw [show (fun z : Phase3 ↦ z.1 i) = qProj i from funext fun z ↦ (qProj_apply i z).symm]
  exact (qProj i).contDiff
private lemma contDiff_pCoord_kepler (i : Fin 3) : ContDiff ℝ ω (fun z : Phase3 ↦ z.2 i) := by
  rw [show (fun z : Phase3 ↦ z.2 i) = pProj i from funext fun z ↦ (pProj_apply i z).symm]
  exact (pProj i).contDiff

/-- Open phase-space domain `{z : Phase3 | x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0}` for `H_{K234}`. -/
def keplerOctantDomain : TopologicalSpace.Opens Phase3 :=
  ⟨{z : Phase3 | z.1 0 ≠ 0 ∧ z.1 1 ≠ 0 ∧ z.1 2 ≠ 0}, by
    have h (i : Fin 3) : IsOpen {z : Phase3 | z.1 i ≠ 0} :=
      isOpen_ne.preimage (contDiff_qCoord_kepler i).continuous
    simpa only [Set.ofPred_and] using (h 0).inter ((h 1).inter (h 2))⟩

/-- Membership characterization for `keplerOctantDomain`. -/
@[simp, grind =] theorem mem_keplerOctantDomain_iff (z : Phase3) :
    z ∈ keplerOctantDomain ↔ z.1 0 ≠ 0 ∧ z.1 1 ≠ 0 ∧ z.1 2 ≠ 0 := by rfl

/-- Every point of `keplerOctantDomain` has nonvanishing Cartesian position coordinates. -/
theorem keplerOctantDomain_coord_ne_zero {z : Phase3} (hz : z ∈ keplerOctantDomain) (i : Fin 3) :
    z.1 i ≠ 0 := by rw [mem_keplerOctantDomain_iff] at hz; fin_cases i <;> tauto

/-- Every point of `keplerOctantDomain` has nonzero position vector `q ≠ 0`. -/
theorem keplerOctantDomain_fst_ne_zero {z : Phase3} (hz : z ∈ keplerOctantDomain) : z.1 ≠ 0 :=
  fun h0 ↦ (mem_keplerOctantDomain_iff z).mp hz |>.1 (by simp [h0])

/-- Every point of `keplerOctantDomain` has strictly positive Euclidean position norm `‖q‖ > 0`. -/
theorem keplerOctantDomain_norm_pos {z : Phase3} (hz : z ∈ keplerOctantDomain) : 0 < ‖z.1‖ :=
  norm_pos_iff.mpr (keplerOctantDomain_fst_ne_zero hz)

/-- Every point of `keplerOctantDomain` has nonzero Euclidean position norm `‖q‖ ≠ 0`. -/
theorem keplerOctantDomain_norm_ne_zero {z : Phase3} (hz : z ∈ keplerOctantDomain) : ‖z.1‖ ≠ 0 :=
  (keplerOctantDomain_norm_pos hz).ne'

/-- Sign-selected strict open octant inside `keplerOctantDomain`. -/
def keplerOctant (ε : Fin 3 → Bool) : Set Phase3 := octantPhaseSet ε (fun _ ↦ True)

/-- Every octant `keplerOctant ε` is open in `Phase3`. -/
theorem isOpen_keplerOctant (ε : Fin 3 → Bool) : IsOpen (keplerOctant ε) :=
  isOpen_octantPhaseSet ε (by simp)

/-- Every octant `keplerOctant ε` is preconnected. -/
theorem isPreconnected_keplerOctant (ε : Fin 3 → Bool) : IsPreconnected (keplerOctant ε) :=
  isPreconnected_octantPhaseSet_convex ε (by simpa using convex_univ)

/-- Each octant `keplerOctant ε` is contained in `keplerOctantDomain`. -/
theorem keplerOctant_subset (ε : Fin 3 → Bool) :
    keplerOctant ε ⊆ (keplerOctantDomain : Set Phase3) := by
  intro z hz
  have hall : ∀ i : Fin 3, z.1 i ≠ 0 := fun i ↦ by
    have hi := (mem_octantPhaseSet_iff.mp hz).1 i; cases h : ε i <;> simp [h] at hi <;> linarith
  exact ⟨hall 0, hall 1, hall 2⟩

/-- The eight strict octants cover `keplerOctantDomain`. -/
theorem keplerOctantDomain_subset_iUnion :
    (keplerOctantDomain : Set Phase3) ⊆ ⋃ ε : Fin 3 → Bool, keplerOctant ε := by
  intro z hz
  obtain ⟨ε, hε⟩ := exists_octantPhaseSet_of_ne_zero (P := fun _ ↦ True)
    (keplerOctantDomain_coord_ne_zero hz) trivial
  exact Set.mem_iUnion.mpr ⟨ε, hε⟩

/-- Centrifugal coupling vector `![k₂, k₃, k₄]` associated with the Cartesian axes `(x, y, z)`. -/
def keplerCoeff (k₂ k₃ k₄ : ℝ) : Fin 3 → ℝ := ![k₂, k₃, k₄]

/-- Zero-th entry of `keplerCoeff`. -/
@[simp, grind =] theorem keplerCoeff_zero (k₂ k₃ k₄ : ℝ) : keplerCoeff k₂ k₃ k₄ 0 = k₂ := by rfl
/-- First entry of `keplerCoeff`. -/
@[simp, grind =] theorem keplerCoeff_one (k₂ k₃ k₄ : ℝ) : keplerCoeff k₂ k₃ k₄ 1 = k₃ := by rfl
/-- Second entry of `keplerCoeff`. -/
@[simp, grind =] theorem keplerCoeff_two (k₂ k₃ k₄ : ℝ) : keplerCoeff k₂ k₃ k₄ 2 = k₄ := by rfl

/-- Potential `V_{K234}(q) = k_1 / ‖q‖ + k_2 / x^2 + k_3 / y^2 + k_4 / z^2` (Eq. (38)). -/
def potK234 (k₁ k₂ k₃ k₄ : ℝ) (q : E3) : ℝ :=
  k₁ / ‖q‖ + k₂ / q 0 ^ 2 + k₃ / q 1 ^ 2 + k₄ / q 2 ^ 2

/-- Definitional formula for `potK234`. -/
theorem potK234_def (k₁ k₂ k₃ k₄ : ℝ) (q : E3) :
    potK234 k₁ k₂ k₃ k₄ q = k₁ / ‖q‖ + k₂ / q 0 ^ 2 + k₃ / q 1 ^ 2 + k₄ / q 2 ^ 2 := by rfl

/-- Euclidean Kepler-related Hamiltonian `H_{K234} = (1/2) ‖p‖^2 + V_{K234}(q)` (Eq. (38)). -/
def hamK234Kepler (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) : ℝ :=
  (1 / 2 : ℝ) * ‖z.2‖ ^ 2 + potK234 k₁ k₂ k₃ k₄ z.1

/-- Definitional formula for `hamK234Kepler` in terms of `potK234`. -/
theorem hamK234Kepler_eq (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) :
    hamK234Kepler k₁ k₂ k₃ k₄ z = (1 / 2 : ℝ) * ‖z.2‖ ^ 2 + potK234 k₁ k₂ k₃ k₄ z.1 := by rfl

/-- Definitional formula for `hamK234Kepler`. -/
theorem hamK234Kepler_def (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) :
    hamK234Kepler k₁ k₂ k₃ k₄ z =
      (1 / 2 : ℝ) * ‖z.2‖ ^ 2 +
        (k₁ / ‖z.1‖ + k₂ / z.1 0 ^ 2 + k₃ / z.1 1 ^ 2 + k₄ / z.1 2 ^ 2) := by rfl

/-- Restriction of `hamK234Kepler` to the open phase-space domain `keplerOctantDomain`. -/
def hamK234KeplerOn (k₁ k₂ k₃ k₄ : ℝ) (z : keplerOctantDomain) : ℝ :=
  hamK234Kepler k₁ k₂ k₃ k₄ z.1

/-- Position gradient `∇_q H_{K234}(z)` on `keplerOctantDomain`. -/
def keplerHamK234GradQ (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) : E3 :=
  (-k₁ / ‖z.1‖ ^ 3) • z.1 + (-2 * k₂ / z.1 0 ^ 3) • e3 0 +
    (-2 * k₃ / z.1 1 ^ 3) • e3 1 + (-2 * k₄ / z.1 2 ^ 3) • e3 2

/-- `keplerHamK234GradQ` depends only on the position `q`, not on momentum `p`. -/
theorem keplerHamK234GradQ_snd_indep (k₁ k₂ k₃ k₄ : ℝ) (q p₁ p₂ : E3) :
    keplerHamK234GradQ k₁ k₂ k₃ k₄ (q, p₁) = keplerHamK234GradQ k₁ k₂ k₃ k₄ (q, p₂) := by rfl

/-- Coordinate value `(∇_q H_{K234}(z))_a = -k_1 q_a / ‖q‖^3 - 2 k_a / q_a^3`. -/
theorem keplerHamK234GradQ_apply (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) (a : Fin 3) :
    keplerHamK234GradQ k₁ k₂ k₃ k₄ z a =
      -k₁ * z.1 a / ‖z.1‖ ^ 3 - 2 * keplerCoeff k₂ k₃ k₄ a / z.1 a ^ 3 := by
  match a with
  | 0 | 1 | 2 =>
    simp only [keplerHamK234GradQ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      keplerCoeff_zero, keplerCoeff_one, keplerCoeff_two]; norm_num; ring

/-- Radial virial pairing `⟪q, ∇_q H_{K234}⟫ = -2 V_{K234}(q) + k_1 / ‖q‖`. -/
theorem inner_fst_keplerHamK234GradQ (k₁ k₂ k₃ k₄ : ℝ) {z : Phase3}
    (hz : z ∈ keplerOctantDomain) :
    ⟪z.1, keplerHamK234GradQ k₁ k₂ k₃ k₄ z⟫ = -2 * potK234 k₁ k₂ k₃ k₄ z.1 + k₁ / ‖z.1‖ := by
  simp only [keplerHamK234GradQ, potK234_def, inner_add_right, inner_smul_right, inner_e3_right,
    real_inner_self_eq_norm_sq]
  field_simp [keplerOctantDomain_coord_ne_zero hz 0, keplerOctantDomain_coord_ne_zero hz 1,
    keplerOctantDomain_coord_ne_zero hz 2, keplerOctantDomain_norm_ne_zero hz]; ring

/-- Fréchet derivative of `hamK234Kepler` at any point of `keplerOctantDomain`. -/
theorem hasFDerivAt_hamK234Kepler (k₁ k₂ k₃ k₄ : ℝ) {z : Phase3}
    (hz : z ∈ keplerOctantDomain) :
    HasFDerivAt (hamK234Kepler k₁ k₂ k₃ k₄)
      ((innerSL ℝ (keplerHamK234GradQ k₁ k₂ k₃ k₄ z)).coprod (innerSL ℝ z.2)) z := by
  have hkin : HasFDerivAt (fun y : Phase3 ↦ (1 / 2 : ℝ) * ‖y.2‖ ^ 2)
      ((innerSL ℝ (0 : E3)).coprod (innerSL ℝ z.2)) z := by
    refine ((hasFDerivAt_pNormSq z).const_mul (1 / 2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_left,
      zero_add, inner_smul_left, smul_eq_mul, conj_trivial]; ring
  have h1 := hasFDerivAt_const_div_qNorm k₁ (keplerOctantDomain_fst_ne_zero hz)
  have h2 := hasFDerivAt_const_div_qSq k₂ 0 (keplerOctantDomain_coord_ne_zero hz 0)
  have h3 := hasFDerivAt_const_div_qSq k₃ 1 (keplerOctantDomain_coord_ne_zero hz 1)
  have h4 := hasFDerivAt_const_div_qSq k₄ 2 (keplerOctantDomain_coord_ne_zero hz 2)
  refine (hkin.add (((h1.add h2).add h3).add h4)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [add_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_left,
    add_zero, zero_add, keplerHamK234GradQ, inner_add_left]; ring

/-- `hamK234Kepler` is real-analytic (`C^ω`) on `keplerOctantDomain`. -/
theorem contDiffOn_hamK234Kepler (k₁ k₂ k₃ k₄ : ℝ) :
    ContDiffOn ℝ ω (hamK234Kepler k₁ k₂ k₃ k₄) keplerOctantDomain := by
  have hpnorm : ContDiffOn ℝ ω (fun z : Phase3 ↦ ‖z.2‖ ^ 2) keplerOctantDomain :=
    (contDiff_norm_sq_e3.comp (ContinuousLinearMap.snd ℝ E3 E3).contDiff).contDiffOn
  have hqnorm : ContDiffOn ℝ ω (fun z : Phase3 ↦ ‖z.1‖) keplerOctantDomain :=
    (contDiffOn_norm_e3 (s := {q : E3 | q ≠ 0}) fun _ hq ↦ hq).comp
      (ContinuousLinearMap.fst ℝ E3 E3).contDiff.contDiffOn
      fun _ hz ↦ keplerOctantDomain_fst_ne_zero hz
  have hqdiv (i : Fin 3) (c : ℝ) :
      ContDiffOn ℝ ω (fun z : Phase3 ↦ c / z.1 i ^ 2) keplerOctantDomain :=
    contDiffOn_const.div ((contDiff_qCoord_kepler i).contDiffOn.pow 2)
      fun _ hz ↦ pow_ne_zero 2 (keplerOctantDomain_coord_ne_zero hz i)
  have h1 : ContDiffOn ℝ ω (fun z : Phase3 ↦ k₁ / ‖z.1‖) keplerOctantDomain :=
    contDiffOn_const.div hqnorm fun _ hz ↦ keplerOctantDomain_norm_ne_zero hz
  exact (contDiffOn_const.mul hpnorm).add
    (((h1.add (hqdiv 0 k₂)).add (hqdiv 1 k₃)).add (hqdiv 2 k₄))

/-- `hamK234KeplerOn` is smooth on the open symplectic manifold `keplerOctantDomain`. -/
theorem contMDiff_hamK234KeplerOn (k₁ k₂ k₃ k₄ : ℝ) :
    ContMDiff 𝓘(ℝ, Phase3) 𝓘(ℝ) ∞ (hamK234KeplerOn k₁ k₂ k₃ k₄) :=
  contMDiff_on_open (contDiffOn_hamK234Kepler k₁ k₂ k₃ k₄)

/-- `hamK234Kepler` is invariant under every coordinate sign reflection `signReflect b`. -/
theorem hamK234Kepler_signReflect (k₁ k₂ k₃ k₄ : ℝ) (b : Fin 3 → Bool) (z : Phase3) :
    hamK234Kepler k₁ k₂ k₃ k₄ (signReflect b z) = hamK234Kepler k₁ k₂ k₃ k₄ z := by
  simp only [hamK234Kepler_def, signReflect_norm_sq_snd, signReflect_norm_fst, signReflect_fst,
    mul_pow, signCoord_sq, one_mul]

private lemma diffAt_of_cd {Ω : TopologicalSpace.Opens Phase3} {F : Phase3 → ℝ}
    (hcd : ContDiffOn ℝ ω F Ω) {z : Phase3} (hz : z ∈ Ω) : DifferentiableAt ℝ F z :=
  ((hcd.of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)).contDiffAt
    (Ω.isOpen.mem_nhds hz)).differentiableAt (by simp)

private lemma keplerPB_ham_eq (k₁ k₂ k₃ k₄ : ℝ) {F : Phase3 → ℝ} (z : keplerOctantDomain)
    (hF : DifferentiableAt ℝ F z.1) :
    (Dynamics.stdSymplecticFormOn E3 keplerOctantDomain).poissonBracket
        (fun y : keplerOctantDomain ↦ F y.1) (hamK234KeplerOn k₁ k₂ k₃ k₄) z =
      (TauCeti.stdSymplecticForm (V := E3)).poissonBracket F (hamK234Kepler k₁ k₂ k₃ k₄) z.1 :=
  stdSymplecticFormOn_poissonBracket_eq (Ω := keplerOctantDomain) (F := F)
    (G := hamK234Kepler k₁ k₂ k₃ k₄) hF (hasFDerivAt_hamK234Kepler k₁ k₂ k₃ k₄ z.2).differentiableAt

end DomainAndHamiltonian

/-! ### 2. Angular-Momentum Integrals and Liouville Integrability (Eq. (39)) -/

section AngularMomentumIntegrals

private lemma stdSymplecticForm_poissonBracket_centrifugalAng_hamK234Kepler
    (k₁ k₂ k₃ k₄ : ℝ) (a b : Fin 3) {z : Phase3} (hz : z ∈ keplerOctantDomain) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (centrifugalAng a b (keplerCoeff k₂ k₃ k₄ a) (keplerCoeff k₂ k₃ k₄ b))
      (hamK234Kepler k₁ k₂ k₃ k₄) z = 0 := by
  have ha := keplerOctantDomain_coord_ne_zero hz a
  have hb := keplerOctantDomain_coord_ne_zero hz b
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_centrifugalAng a b _ _ ha hb)
    (hasFDerivAt_hamK234Kepler k₁ k₂ k₃ k₄ hz)]
  simp only [inner_add_left, inner_smul_left, inner_e3_left, conj_trivial]
  rw [keplerHamK234GradQ_apply k₁ k₂ k₃ k₄ z a, keplerHamK234GradQ_apply k₁ k₂ k₃ k₄ z b]
  field_simp [ha, hb, keplerOctantDomain_norm_ne_zero hz]; ring

/-- Ambient Poisson bracket `{K_{J1}, H_{K234}} = 0` on `keplerOctantDomain` (Eq. (39)). -/
theorem stdSymplecticForm_poissonBracket_kj1_hamK234Kepler (k₁ k₂ k₃ k₄ : ℝ) {z : Phase3}
    (hz : z ∈ keplerOctantDomain) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (kj1 k₃ k₄) (hamK234Kepler k₁ k₂ k₃ k₄) z = 0 := by
  rw [funext (kj1_eq_centrifugalAng k₃ k₄)]
  exact stdSymplecticForm_poissonBracket_centrifugalAng_hamK234Kepler k₁ k₂ k₃ k₄ 1 2 hz
/-- Ambient Poisson bracket `{K_{J2}, H_{K234}} = 0` on `keplerOctantDomain` (Eq. (39)). -/
theorem stdSymplecticForm_poissonBracket_kj2_hamK234Kepler (k₁ k₂ k₃ k₄ : ℝ) {z : Phase3}
    (hz : z ∈ keplerOctantDomain) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (kj2 k₂ k₄) (hamK234Kepler k₁ k₂ k₃ k₄) z = 0 := by
  rw [funext (kj2_eq_centrifugalAng k₂ k₄)]
  exact stdSymplecticForm_poissonBracket_centrifugalAng_hamK234Kepler k₁ k₂ k₃ k₄ 0 2 hz
/-- Ambient Poisson bracket `{K_{J3}, H_{K234}} = 0` on `keplerOctantDomain` (Eq. (39)). -/
theorem stdSymplecticForm_poissonBracket_kj3_hamK234Kepler (k₁ k₂ k₃ k₄ : ℝ) {z : Phase3}
    (hz : z ∈ keplerOctantDomain) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (kj3 k₂ k₃) (hamK234Kepler k₁ k₂ k₃ k₄) z = 0 := by
  rw [funext (kj3_eq_centrifugalAng k₂ k₃)]
  exact stdSymplecticForm_poissonBracket_centrifugalAng_hamK234Kepler k₁ k₂ k₃ k₄ 0 1 hz

/-- Real-analyticity (`C^ω`) of `kj1` on `keplerOctantDomain`. -/
theorem contDiffOn_kj1_kepler (k₃ k₄ : ℝ) : ContDiffOn ℝ ω (kj1 k₃ k₄) keplerOctantDomain := by
  rw [funext (kj1_eq_centrifugalAng k₃ k₄)]
  exact contDiffOn_centrifugalAng 1 2 k₃ k₄ (fun _ hz ↦ keplerOctantDomain_coord_ne_zero hz 1)
    (fun _ hz ↦ keplerOctantDomain_coord_ne_zero hz 2)
/-- Real-analyticity (`C^ω`) of `kj2` on `keplerOctantDomain`. -/
theorem contDiffOn_kj2_kepler (k₂ k₄ : ℝ) : ContDiffOn ℝ ω (kj2 k₂ k₄) keplerOctantDomain := by
  rw [funext (kj2_eq_centrifugalAng k₂ k₄)]
  exact contDiffOn_centrifugalAng 0 2 k₂ k₄ (fun _ hz ↦ keplerOctantDomain_coord_ne_zero hz 0)
    (fun _ hz ↦ keplerOctantDomain_coord_ne_zero hz 2)
/-- Real-analyticity (`C^ω`) of `kj3` on `keplerOctantDomain`. -/
theorem contDiffOn_kj3_kepler (k₂ k₃ : ℝ) : ContDiffOn ℝ ω (kj3 k₂ k₃) keplerOctantDomain := by
  rw [funext (kj3_eq_centrifugalAng k₂ k₃)]
  exact contDiffOn_centrifugalAng 0 1 k₂ k₃ (fun _ hz ↦ keplerOctantDomain_coord_ne_zero hz 0)
    (fun _ hz ↦ keplerOctantDomain_coord_ne_zero hz 1)

private lemma isFirstIntegral_of_contDiffOn_pb (k₁ k₂ k₃ k₄ : ℝ) {F : Phase3 → ℝ}
    (hcd : ContDiffOn ℝ ω F keplerOctantDomain)
    (hpb : ∀ z ∈ keplerOctantDomain,
      (TauCeti.stdSymplecticForm (V := E3)).poissonBracket F (hamK234Kepler k₁ k₂ k₃ k₄) z = 0) :
    (Dynamics.stdSymplecticFormOn E3 keplerOctantDomain).IsFirstIntegral
      (hamK234KeplerOn k₁ k₂ k₃ k₄) (fun z : keplerOctantDomain ↦ F z.1) := by
  rw [TauCeti.SmoothTwoForm.isFirstIntegral_iff]; intro z
  rw [keplerPB_ham_eq k₁ k₂ k₃ k₄ z (diffAt_of_cd hcd z.2)]; exact hpb z.1 z.2

/-- `K_{J1}` is a first integral of `hamK234KeplerOn` on `keplerOctantDomain`. -/
theorem isFirstIntegral_kj1_kepler (k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 keplerOctantDomain).IsFirstIntegral
      (hamK234KeplerOn k₁ k₂ k₃ k₄) (fun z ↦ kj1 k₃ k₄ z.1) :=
  isFirstIntegral_of_contDiffOn_pb k₁ k₂ k₃ k₄ (contDiffOn_kj1_kepler k₃ k₄)
    fun _ hz ↦ stdSymplecticForm_poissonBracket_kj1_hamK234Kepler k₁ k₂ k₃ k₄ hz
/-- `K_{J2}` is a first integral of `hamK234KeplerOn` on `keplerOctantDomain`. -/
theorem isFirstIntegral_kj2_kepler (k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 keplerOctantDomain).IsFirstIntegral
      (hamK234KeplerOn k₁ k₂ k₃ k₄) (fun z ↦ kj2 k₂ k₄ z.1) :=
  isFirstIntegral_of_contDiffOn_pb k₁ k₂ k₃ k₄ (contDiffOn_kj2_kepler k₂ k₄)
    fun _ hz ↦ stdSymplecticForm_poissonBracket_kj2_hamK234Kepler k₁ k₂ k₃ k₄ hz
/-- `K_{J3}` is a first integral of `hamK234KeplerOn` on `keplerOctantDomain`. -/
theorem isFirstIntegral_kj3_kepler (k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 keplerOctantDomain).IsFirstIntegral
      (hamK234KeplerOn k₁ k₂ k₃ k₄) (fun z ↦ kj3 k₂ k₃ z.1) :=
  isFirstIntegral_of_contDiffOn_pb k₁ k₂ k₃ k₄ (contDiffOn_kj3_kepler k₂ k₃)
    fun _ hz ↦ stdSymplecticForm_poissonBracket_kj3_hamK234Kepler k₁ k₂ k₃ k₄ hz

/-- Total centrifugal angular momentum `K_{J1} + K_{J2} + K_{J3}` is a first integral of
`hamK234KeplerOn`. -/
theorem isFirstIntegral_kjSum_kepler (k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 keplerOctantDomain).IsFirstIntegral
      (hamK234KeplerOn k₁ k₂ k₃ k₄)
      (fun z : keplerOctantDomain ↦ kj1 k₃ k₄ z.1 + kj2 k₂ k₄ z.1 + kj3 k₂ k₃ z.1) := by
  rw [TauCeti.SmoothTwoForm.isFirstIntegral_iff]; intro z
  have hd1 := (contMDiff_on_open (contDiffOn_kj1_kepler k₃ k₄) z).mdifferentiableAt (by simp)
  have hd2 := (contMDiff_on_open (contDiffOn_kj2_kepler k₂ k₄) z).mdifferentiableAt (by simp)
  have hd3 := (contMDiff_on_open (contDiffOn_kj3_kepler k₂ k₃) z).mdifferentiableAt (by simp)
  set σ := Dynamics.stdSymplecticFormOn E3 keplerOctantDomain
  change σ.poissonBracket (((fun y : keplerOctantDomain ↦ kj1 k₃ k₄ y.1) +
    (fun y : keplerOctantDomain ↦ kj2 k₂ k₄ y.1)) +
    (fun y : keplerOctantDomain ↦ kj3 k₂ k₃ y.1)) (hamK234KeplerOn k₁ k₂ k₃ k₄) z = 0
  rw [σ.poissonBracket_add_left (hd1.add hd2) hd3, σ.poissonBracket_add_left hd1 hd2,
    (TauCeti.SmoothTwoForm.isFirstIntegral_iff.mp (isFirstIntegral_kj1_kepler k₁ k₂ k₃ k₄)) z,
    (TauCeti.SmoothTwoForm.isFirstIntegral_iff.mp (isFirstIntegral_kj2_kepler k₁ k₂ k₃ k₄)) z,
    (TauCeti.SmoothTwoForm.isFirstIntegral_iff.mp (isFirstIntegral_kj3_kepler k₁ k₂ k₃ k₄)) z]
  ring

/-- Involution `{K_{J1}, K_{J2} + K_{J3}} = 0` on `keplerOctantDomain` (Eq. (39)). -/
theorem poissonBracket_kj1_add_kj2_kj3_kepler (k₂ k₃ k₄ : ℝ) (z : keplerOctantDomain) :
    (Dynamics.stdSymplecticFormOn E3 keplerOctantDomain).poissonBracket
      (fun y : keplerOctantDomain ↦ kj1 k₃ k₄ y.1)
      (fun y : keplerOctantDomain ↦ kj2 k₂ k₄ y.1 + kj3 k₂ k₃ y.1) z = 0 := by
  have heq := stdSymplecticFormOn_poissonBracket_eq (Ω := keplerOctantDomain) (F := kj1 k₃ k₄)
    (G := fun y ↦ kj2 k₂ k₄ y + kj3 k₂ k₃ y) (z := z)
    (diffAt_of_cd (contDiffOn_kj1_kepler k₃ k₄) z.2)
    (diffAt_of_cd ((contDiffOn_kj2_kepler k₂ k₄).add (contDiffOn_kj3_kepler k₂ k₃)) z.2)
  change (Dynamics.stdSymplecticFormOn E3 keplerOctantDomain).poissonBracket
    (Set.domRestrict keplerOctantDomain (kj1 k₃ k₄))
    (Set.domRestrict keplerOctantDomain (fun y ↦ kj2 k₂ k₄ y + kj3 k₂ k₃ y)) z = 0
  rw [heq]
  exact stdSymplecticForm_poissonBracket_kj1_add_kj2_kj3 k₂ k₃ k₄
    (keplerOctantDomain_coord_ne_zero z.2 0) (keplerOctantDomain_coord_ne_zero z.2 1)
    (keplerOctantDomain_coord_ne_zero z.2 2)

/-- Involution `{K_{J1}, K_{J1} + K_{J2} + K_{J3}} = 0` on `keplerOctantDomain`. -/
theorem poissonBracket_kj1_kjSum_kepler (k₂ k₃ k₄ : ℝ) (z : keplerOctantDomain) :
    (Dynamics.stdSymplecticFormOn E3 keplerOctantDomain).poissonBracket
      (fun y : keplerOctantDomain ↦ kj1 k₃ k₄ y.1)
      (fun y : keplerOctantDomain ↦ kj1 k₃ k₄ y.1 + kj2 k₂ k₄ y.1 + kj3 k₂ k₃ y.1) z = 0 := by
  set σ := Dynamics.stdSymplecticFormOn E3 keplerOctantDomain
  have h1 : (fun y : keplerOctantDomain ↦ kj1 k₃ k₄ y.1 + kj2 k₂ k₄ y.1 + kj3 k₂ k₃ y.1) =
      (fun y : keplerOctantDomain ↦ kj1 k₃ k₄ y.1) +
        (fun y : keplerOctantDomain ↦ kj2 k₂ k₄ y.1 + kj3 k₂ k₃ y.1) := by
    ext y; simp only [Pi.add_apply]; ring
  have hmd1 := (contMDiff_on_open (contDiffOn_kj1_kepler k₃ k₄) z).mdifferentiableAt (by simp)
  have hmd23 := (contMDiff_on_open ((contDiffOn_kj2_kepler k₂ k₄).add
    (contDiffOn_kj3_kepler k₂ k₃)) z).mdifferentiableAt (by simp)
  rw [h1, σ.poissonBracket_add_right hmd1 hmd23, σ.poissonBracket_self,
    poissonBracket_kj1_add_kj2_kj3_kepler k₂ k₃ k₄ z, zero_add]

private lemma coeff_C_zero (c : ℝ) {k : ℕ} (hk : 0 < k) : (Polynomial.C c).coeff k = 0 := by
  rw [Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega)]
private lemma coeff_lin_zero (c : ℝ) {k : ℕ} (hk : 1 < k) :
    (Polynomial.C c * Polynomial.X).coeff k = 0 := by
  rw [Polynomial.coeff_C_mul_X, ite_eq_right_iff.mpr (by omega)]
private lemma coeff_quad_zero (a b : ℝ) {k : ℕ} (hk : 2 < k) :
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b).coeff k = 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero]
private lemma coeff_cubic_zero (a b : ℝ) {k : ℕ} (hk : 3 < k) :
    (Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X).coeff k = 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero]
private lemma coeff_quartic_zero (a b c : ℝ) {k : ℕ} (hk : 4 < k) :
    (Polynomial.C a * Polynomial.X ^ 4 + Polynomial.C b * Polynomial.X ^ 2 +
      Polynomial.C c).coeff k = 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero, add_zero]
private lemma coeff_lin_one (c : ℝ) : (Polynomial.C c * Polynomial.X).coeff 1 = c := by
  rw [Polynomial.coeff_C_mul_X, ite_eq_left_iff.mpr (by omega)]
private lemma coeff_quad_two (a b : ℝ) :
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b).coeff 2 = a := by
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
    ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero]
private lemma coeff_cubic_three (a b : ℝ) :
    (Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X).coeff 3 = a := by
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero]
private lemma coeff_quartic_four (a b c : ℝ) :
    (Polynomial.C a * Polynomial.X ^ 4 + Polynomial.C b * Polynomial.X ^ 2 +
      Polynomial.C c).coeff 4 = a := by
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C, ite_eq_left_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero, add_zero]

/-- Polynomial evaluation of `fderiv` of `centrifugalAng a b c_a c_b` along `(q, t • p₀)` in the
momentum direction `(0, e3 j)`. -/
theorem fderiv_centrifugalAng_snd_ray (a b : Fin 3) (c_a c_b : ℝ) {q : E3} (p₀ : E3)
    (ha : q a ≠ 0) (hb : q b ≠ 0) (t : ℝ) (j : Fin 3) :
    fderiv ℝ (centrifugalAng a b c_a c_b) (q, t • p₀) (0, e3 j) =
      Polynomial.eval t
        (Polynomial.C (2 * (q a * p₀ b - q b * p₀ a) *
          (q a * e3 b j - q b * e3 a j)) * Polynomial.X) := by
  rw [(hasFDerivAt_centrifugalAng a b c_a c_b (z := (q, t • p₀)) ha hb).fderiv]
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_right, zero_add,
    inner_add_left, inner_smul_left, inner_e3_right, e3_apply, PiLp.smul_apply, smul_eq_mul,
    conj_trivial, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring

/-- Polynomial evaluation of `fderiv` of `centrifugalAng a b c_a c_b` along `(q, t • p₀)` in the
position direction `(e3 j, 0)`. -/
theorem fderiv_centrifugalAng_fst_ray (a b : Fin 3) (c_a c_b : ℝ) {q : E3} (p₀ : E3)
    (ha : q a ≠ 0) (hb : q b ≠ 0) (t : ℝ) (j : Fin 3) :
    fderiv ℝ (centrifugalAng a b c_a c_b) (q, t • p₀) (e3 j, 0) =
      Polynomial.eval t
        (Polynomial.C (2 * (q a * p₀ b - q b * p₀ a) *
            (p₀ b * e3 a j - p₀ a * e3 b j)) * Polynomial.X ^ 2 +
          Polynomial.C ((-4 * c_a * q b ^ 2 / q a ^ 3 + 4 * c_b * q a / q b ^ 2) * e3 a j +
            (4 * c_a * q b / q a ^ 2 - 4 * c_b * q a ^ 2 / q b ^ 3) * e3 b j)) := by
  rw [(hasFDerivAt_centrifugalAng a b c_a c_b (z := (q, t • p₀)) ha hb).fderiv]
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_right, add_zero,
    inner_add_left, inner_smul_left, inner_e3_right, e3_apply, PiLp.smul_apply, smul_eq_mul,
    conj_trivial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]; ring

private def angConstQ0 (u v : Fin 3) (cu cv : ℝ) (j : Fin 3) : ℝ :=
  let q₀ : E3 := !₂[(1 : ℝ), 2, 2]
  (-4 * cu * q₀ v ^ 2 / q₀ u ^ 3 + 4 * cv * q₀ u / q₀ v ^ 2) * e3 u j +
    (4 * cu * q₀ v / q₀ u ^ 2 - 4 * cv * q₀ u ^ 2 / q₀ v ^ 3) * e3 v j

private lemma fderiv_kj1_snd_q0 (k₃ k₄ t : ℝ) (j : Fin 3) :
    fderiv ℝ (kj1 k₃ k₄) (!₂[(1 : ℝ), 2, 2], t • !₂[(1 : ℝ), 3, 5]) (0, e3 j) =
      Polynomial.eval t (Polynomial.C (![(0 : ℝ), -16, 16] j) * Polynomial.X) := by
  rw [funext (kj1_eq_centrifugalAng k₃ k₄),
    fderiv_centrifugalAng_snd_ray 1 2 k₃ k₄ _ (by simp) (by simp) t j]
  match j with
  | 0 | 1 | 2 =>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e3_apply,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ↓reduceIte, Fin.reduceEq]; ring
private lemma fderiv_kj2_snd_q0 (k₂ k₄ t : ℝ) (j : Fin 3) :
    fderiv ℝ (kj2 k₂ k₄) (!₂[(1 : ℝ), 2, 2], t • !₂[(1 : ℝ), 3, 5]) (0, e3 j) =
      Polynomial.eval t (Polynomial.C (![(-12 : ℝ), 0, 6] j) * Polynomial.X) := by
  rw [funext (kj2_eq_centrifugalAng k₂ k₄),
    fderiv_centrifugalAng_snd_ray 0 2 k₂ k₄ _ (by simp) (by simp) t j]
  match j with
  | 0 | 1 | 2 =>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e3_apply,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ↓reduceIte, Fin.reduceEq]; ring
private lemma fderiv_kj3_snd_q0 (k₂ k₃ t : ℝ) (j : Fin 3) :
    fderiv ℝ (kj3 k₂ k₃) (!₂[(1 : ℝ), 2, 2], t • !₂[(1 : ℝ), 3, 5]) (0, e3 j) =
      Polynomial.eval t (Polynomial.C (![(-4 : ℝ), 2, 0] j) * Polynomial.X) := by
  rw [funext (kj3_eq_centrifugalAng k₂ k₃),
    fderiv_centrifugalAng_snd_ray 0 1 k₂ k₃ _ (by simp) (by simp) t j]
  match j with
  | 0 | 1 | 2 =>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e3_apply,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ↓reduceIte, Fin.reduceEq]; ring
private lemma fderiv_kj1_fst_q0 (k₃ k₄ t : ℝ) (j : Fin 3) :
    fderiv ℝ (kj1 k₃ k₄) (!₂[(1 : ℝ), 2, 2], t • !₂[(1 : ℝ), 3, 5]) (e3 j, 0) =
      Polynomial.eval t (Polynomial.C (![(0 : ℝ), 40, -24] j) * Polynomial.X ^ 2 +
        Polynomial.C (angConstQ0 1 2 k₃ k₄ j)) := by
  rw [funext (kj1_eq_centrifugalAng k₃ k₄),
    fderiv_centrifugalAng_fst_ray 1 2 k₃ k₄ _ (by simp) (by simp) t j]
  match j with
  | 0 | 1 | 2 =>
    simp only [angConstQ0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, e3_apply, ↓reduceIte, Fin.reduceEq]; ring
private lemma fderiv_kj2_fst_q0 (k₂ k₄ t : ℝ) (j : Fin 3) :
    fderiv ℝ (kj2 k₂ k₄) (!₂[(1 : ℝ), 2, 2], t • !₂[(1 : ℝ), 3, 5]) (e3 j, 0) =
      Polynomial.eval t (Polynomial.C (![(30 : ℝ), 0, -6] j) * Polynomial.X ^ 2 +
        Polynomial.C (angConstQ0 0 2 k₂ k₄ j)) := by
  rw [funext (kj2_eq_centrifugalAng k₂ k₄),
    fderiv_centrifugalAng_fst_ray 0 2 k₂ k₄ _ (by simp) (by simp) t j]
  match j with
  | 0 | 1 | 2 =>
    simp only [angConstQ0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, e3_apply, ↓reduceIte, Fin.reduceEq]; ring
private lemma fderiv_kj3_fst_q0 (k₂ k₃ t : ℝ) (j : Fin 3) :
    fderiv ℝ (kj3 k₂ k₃) (!₂[(1 : ℝ), 2, 2], t • !₂[(1 : ℝ), 3, 5]) (e3 j, 0) =
      Polynomial.eval t (Polynomial.C (![(6 : ℝ), -2, 0] j) * Polynomial.X ^ 2 +
        Polynomial.C (angConstQ0 0 1 k₂ k₃ j)) := by
  rw [funext (kj3_eq_centrifugalAng k₂ k₃),
    fderiv_centrifugalAng_fst_ray 0 1 k₂ k₃ _ (by simp) (by simp) t j]
  match j with
  | 0 | 1 | 2 =>
    simp only [angConstQ0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, e3_apply, ↓reduceIte, Fin.reduceEq]; ring

/-- Functional independence `dK_{J1} ∧ dK_{J2} ∧ dK_{J3} ≠ 0` on `keplerOctantDomain`
(Eq. (39)). -/
theorem wedge_kj_ne_zero_kepler (k₂ k₃ k₄ : ℝ) :
    ∃ z₀ : keplerOctantDomain,
      Dynamics.wedgeOneForms (I := 𝓘(ℝ, Phase3)) (M := keplerOctantDomain) 3
        (fun i ↦ TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Phase3)
          (fun z : keplerOctantDomain ↦ ![kj1 k₃ k₄ z.1, kj2 k₂ k₄ z.1, kj3 k₂ k₃ z.1] i))) z₀ ≠
        0 := by
  let M : Matrix (Fin 3) (Fin 3) (Polynomial ℝ) := Matrix.of ![
    ![Polynomial.C (0 : ℝ) * Polynomial.X, Polynomial.C (-16 : ℝ) * Polynomial.X,
      Polynomial.C (0 : ℝ) * Polynomial.X ^ 2 + Polynomial.C (angConstQ0 1 2 k₃ k₄ 0)],
    ![Polynomial.C (-12 : ℝ) * Polynomial.X, Polynomial.C (0 : ℝ) * Polynomial.X,
      Polynomial.C (30 : ℝ) * Polynomial.X ^ 2 + Polynomial.C (angConstQ0 0 2 k₂ k₄ 0)],
    ![Polynomial.C (-4 : ℝ) * Polynomial.X, Polynomial.C (2 : ℝ) * Polynomial.X,
      Polynomial.C (6 : ℝ) * Polynomial.X ^ 2 + Polynomial.C (angConstQ0 0 1 k₂ k₃ 0)]]
  have hdeg : ∀ (i j : Fin 3) (k : ℕ),
      (![1, 1, 1] : Fin 3 → ℕ) i + (![0, 0, 1] : Fin 3 → ℕ) j < k → (M i j).coeff k = 0 := by
    intro i j k hk; match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1 => exact coeff_lin_zero _ hk
    | 0, 2 | 1, 2 | 2, 2 => exact coeff_quad_zero _ _ hk
  have hdet_lead :
      (Matrix.of fun i j : Fin 3 ↦ (M i j).coeff ((![1, 1, 1] i) + (![0, 0, 1] j))).det ≠ 0 := by
    have hlead : (Matrix.of fun i j : Fin 3 ↦ (M i j).coeff ((![1, 1, 1] i) + (![0, 0, 1] j))) =
        Matrix.of ![![0, -16, 0], ![-12, 0, 30], ![-4, 2, 6]] := by
      ext i j; match i, j with
      | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1 => exact coeff_lin_one _
      | 0, 2 | 1, 2 | 2, 2 => exact coeff_quad_two _ _
    rw [hlead, Matrix.det_fin_three]; norm_num
  obtain ⟨t, ht⟩ := Dynamics.exists_eval_det_ne_zero_of_weighted_lead_det_ne_zero 3
    ![1, 1, 1] ![0, 0, 1] M hdeg hdet_lead
  let F₀ : Phase3 → Fin 3 → ℝ := fun z ↦ ![kj1 k₃ k₄ z, kj2 k₂ k₄ z, kj3 k₂ k₃ z]
  let w : Fin 3 → Phase3 := ![(0, e3 0), (0, e3 1), (e3 0, 0)]
  let z₀ : keplerOctantDomain := ⟨(!₂[(1 : ℝ), 2, 2], t • !₂[(1 : ℝ), 3, 5]), by simp⟩
  have hd : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ F₀ y i) z₀.1 := by
    intro i; match i with
    | 0 => exact diffAt_of_cd (contDiffOn_kj1_kepler k₃ k₄) z₀.2
    | 1 => exact diffAt_of_cd (contDiffOn_kj2_kepler k₂ k₄) z₀.2
    | 2 => exact diffAt_of_cd (contDiffOn_kj3_kepler k₂ k₃) z₀.2
  have hmat : (fun i j : Fin 3 ↦ fderiv ℝ F₀ z₀.1 (w j) i) =
      M.map (Polynomial.evalRingHom t) := by
    ext i j; rw [fderiv_pi hd, ContinuousLinearMap.pi_apply]
    match i, j with
    | 0, 0 => exact fderiv_kj1_snd_q0 k₃ k₄ t 0 | 0, 1 => exact fderiv_kj1_snd_q0 k₃ k₄ t 1
    | 0, 2 => exact fderiv_kj1_fst_q0 k₃ k₄ t 0 | 1, 0 => exact fderiv_kj2_snd_q0 k₂ k₄ t 0
    | 1, 1 => exact fderiv_kj2_snd_q0 k₂ k₄ t 1 | 1, 2 => exact fderiv_kj2_fst_q0 k₂ k₄ t 0
    | 2, 0 => exact fderiv_kj3_snd_q0 k₂ k₃ t 0 | 2, 1 => exact fderiv_kj3_snd_q0 k₂ k₃ t 1
    | 2, 2 => exact fderiv_kj3_fst_q0 k₂ k₃ t 0
  exact ⟨z₀, wedgeOneForms_ne_zero_of_exists_det_ne_zero z₀ w
    (differentiableAt_pi.mpr hd) (by rw [hmat]; exact ht)⟩

/-- Base involutive triple `(H_{K234}, K_{J1} + K_{J2} + K_{J3}, K_{J1})` for Liouville
integrability of `hamK234KeplerOn`. -/
def keplerInvolutiveIntegrals (k₁ k₂ k₃ k₄ : ℝ) (z : keplerOctantDomain) : Fin 3 → ℝ :=
  ![hamK234Kepler k₁ k₂ k₃ k₄ z.1,
    kj1 k₃ k₄ z.1 + kj2 k₂ k₄ z.1 + kj3 k₂ k₃ z.1,
    kj1 k₃ k₄ z.1]

/-- **Liouville complete integrability of `H_{K234}`.** The involutive triple
`(H_{K234}, K_{J1} + K_{J2} + K_{J3}, K_{J1})` forms a completely integrable Hamiltonian system on
`keplerOctantDomain` for all `k₁, k₂, k₃, k₄ : ℝ`. -/
theorem isIntegrableSystem_kepler (k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 keplerOctantDomain).IsIntegrableSystem
      (keplerInvolutiveIntegrals k₁ k₂ k₃ k₄) := by
  let F₀ : Phase3 → Fin 3 → ℝ := fun z ↦
    ![hamK234Kepler k₁ k₂ k₃ k₄ z, kj1 k₃ k₄ z + kj2 k₂ k₄ z + kj3 k₂ k₃ z, kj1 k₃ k₄ z]
  have hF₀_cd : ContDiffOn ℝ ω F₀ keplerOctantDomain := by
    refine contDiffOn_pi.2 fun i ↦ ?_
    match i with
    | 0 => exact contDiffOn_hamK234Kepler k₁ k₂ k₃ k₄
    | 1 =>
      exact ((contDiffOn_kj1_kepler k₃ k₄).add (contDiffOn_kj2_kepler k₂ k₄)).add
        (contDiffOn_kj3_kepler k₂ k₃)
    | 2 => exact contDiffOn_kj1_kepler k₃ k₄
  let z₀ : Phase3 := (!₂[(1 : ℝ), 2, 2], (1 : ℝ) • !₂[(1 : ℝ), 3, 5])
  have hz₀ : z₀ ∈ keplerOctantDomain := by simp [z₀]
  have hq_oct : z₀ ∈ keplerOctant (fun _ ↦ true) :=
    mem_octantPhaseSet_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp [z₀], trivial⟩
  let w : Fin 3 → Phase3 := ![(0, e3 0), (0, e3 1), (0, e3 2)]
  have hdet_pos : Matrix.det (fun i j : Fin 3 ↦ fderiv ℝ F₀ z₀ (w j) i) ≠ 0 := by
    have hdH := (hasFDerivAt_hamK234Kepler k₁ k₂ k₃ k₄ hz₀).differentiableAt
    have hd1 := diffAt_of_cd (contDiffOn_kj1_kepler k₃ k₄) hz₀
    have hd2 := diffAt_of_cd (contDiffOn_kj2_kepler k₂ k₄) hz₀
    have hd3 := diffAt_of_cd (contDiffOn_kj3_kepler k₂ k₃) hz₀
    have hdF : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ F₀ y i) z₀ := by
      intro i; match i with
      | 0 => exact hdH | 1 => exact (hd1.fun_add hd2).fun_add hd3 | 2 => exact hd1
    have hmat : (fun i j : Fin 3 ↦ fderiv ℝ F₀ z₀ (w j) i) =
        Matrix.of ![![(1 : ℝ), 3, 5], ![-16, -14, 22], ![0, -16, 16]] := by
      ext i j; rw [fderiv_pi hdF, ContinuousLinearMap.pi_apply]
      have hwj : w j = (0, e3 j) := by match j with | 0 | 1 | 2 => rfl
      rw [hwj]; match i with
      | 0 =>
        change fderiv ℝ (hamK234Kepler k₁ k₂ k₃ k₄) z₀ (0, e3 j) = _
        rw [(hasFDerivAt_hamK234Kepler k₁ k₂ k₃ k₄ hz₀).fderiv]
        match j with | 0 | 1 | 2 => simp [z₀]
      | 1 =>
        change fderiv ℝ (fun y ↦ kj1 k₃ k₄ y + kj2 k₂ k₄ y + kj3 k₂ k₃ y) z₀ (0, e3 j) = _
        rw [fderiv_fun_add (hd1.fun_add hd2) hd3, fderiv_fun_add hd1 hd2, add_apply, add_apply,
          fderiv_kj1_snd_q0, fderiv_kj2_snd_q0, fderiv_kj3_snd_q0]
        match j with | 0 | 1 | 2 => simp; norm_num
      | 2 =>
        change fderiv ℝ (kj1 k₃ k₄) z₀ (0, e3 j) = _
        rw [fderiv_kj1_snd_q0]; match j with | 0 | 1 | 2 => simp
    rw [hmat, Matrix.det_fin_three]; norm_num
  have hdet_all : ∀ b : Fin 3 → Bool, ∃ z ∈ keplerOctant b,
      Matrix.det (fun i j : Fin 3 ↦ fderiv ℝ F₀ z (w j) i) ≠ 0 := by
    refine signReflect_fderiv_det_ne_zero (Ω := keplerOctantDomain) (P := fun _ ↦ True)
      F₀ hF₀_cd keplerOctant_subset (fun _ _ _ ↦ trivial)
      (fun _ _ ↦ 1) (fun _ _ ↦ one_ne_zero) ?_ w
      (fun b col ↦ signCoord b col) ?_ (fun b col ↦ signCoord_ne_zero b col) hq_oct hdet_pos
    · intro b z r; match r with
      | 0 => simp [F₀, hamK234Kepler_signReflect]
      | 1 => simp [F₀, kj1_eq_centrifugalAng, kj2_eq_centrifugalAng, kj3_eq_centrifugalAng,
          centrifugalAng_signReflect]
      | 2 => simp [F₀, kj1_eq_centrifugalAng, centrifugalAng_signReflect]
    · intro b col; match col with | 0 | 1 | 2 => exact signReflect_snd_e3 b _
  exact {
    contMDiff := contMDiff_on_open hF₀_cd
    poissonBracket_eq_zero := fun i j z ↦ by
      set σ := Dynamics.stdSymplecticFormOn E3 keplerOctantDomain
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 => exact σ.poissonBracket_self _ z
      | 0, 1 =>
        rw [← σ.neg_poissonBracket]
        exact neg_eq_zero.mpr ((TauCeti.SmoothTwoForm.isFirstIntegral_iff.mp
          (isFirstIntegral_kjSum_kepler k₁ k₂ k₃ k₄)) z)
      | 0, 2 =>
        rw [← σ.neg_poissonBracket]
        exact neg_eq_zero.mpr ((TauCeti.SmoothTwoForm.isFirstIntegral_iff.mp
          (isFirstIntegral_kj1_kepler k₁ k₂ k₃ k₄)) z)
      | 1, 0 => exact (TauCeti.SmoothTwoForm.isFirstIntegral_iff.mp
          (isFirstIntegral_kjSum_kepler k₁ k₂ k₃ k₄)) z
      | 1, 2 =>
        rw [← σ.neg_poissonBracket]
        exact neg_eq_zero.mpr (poissonBracket_kj1_kjSum_kepler k₂ k₃ k₄ z)
      | 2, 0 => exact (TauCeti.SmoothTwoForm.isFirstIntegral_iff.mp
          (isFirstIntegral_kj1_kepler k₁ k₂ k₃ k₄)) z
      | 2, 1 => exact poissonBracket_kj1_kjSum_kepler k₂ k₃ k₄ z
    dense_setOf_isRegularPoint :=
      Dynamics.dense_setOf_isRegularPoint_of_analytic keplerOctantDomain F₀ hF₀_cd
        (keplerInvolutiveIntegrals k₁ k₂ k₃ k₄) (fun _ ↦ rfl) w keplerOctant
        isOpen_keplerOctant isPreconnected_keplerOctant keplerOctant_subset
        keplerOctantDomain_subset_iUnion hdet_all
    two_mul_card_eq_finrank := by simp
  }

end AngularMomentumIntegrals

/-! ### 3. Runge–Lenz-Related Functions and Coupled Brackets (Eq. (40)) -/

section RungeLenzFunctions

/-- Canonical radial virial scalar `q · p = x p_x + y p_y + z p_z`. -/
def keplerDot (z : Phase3) : ℝ := ⟪z.1, z.2⟫

/-- Definitional formula for `keplerDot`. -/
theorem keplerDot_def (z : Phase3) : keplerDot z = ⟪z.1, z.2⟫ := by rfl

/-- Coordinate expansion `keplerDot z = x p_x + y p_y + z p_z`. -/
theorem keplerDot_eq_coords (z : Phase3) :
    keplerDot z = z.1 0 * z.2 0 + z.1 1 * z.2 1 + z.1 2 * z.2 2 :=
  e3_inner_eq z.1 z.2

/-- Fréchet derivative of `keplerDot`. -/
theorem hasFDerivAt_keplerDot (z : Phase3) :
    HasFDerivAt keplerDot ((innerSL ℝ z.2).coprod (innerSL ℝ z.1)) z := by
  rw [funext keplerDot_eq_coords]
  have h0 := (hasFDerivAt_qCoord 0 z).mul (hasFDerivAt_pCoord 0 z)
  have h1 := (hasFDerivAt_qCoord 1 z).mul (hasFDerivAt_pCoord 1 z)
  have h2 := (hasFDerivAt_qCoord 2 z).mul (hasFDerivAt_pCoord 2 z)
  refine ((h0.add h1).add h2).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    zero_apply, inner_zero_left, add_zero, zero_add, smul_eq_mul, inner_e3_left]
  rw [e3_inner_eq z.2 dq, e3_inner_eq z.1 dp]; ring

/-- `keplerDot` is real-analytic (`C^ω`) on `Phase3`. -/
theorem contDiff_keplerDot : ContDiff ℝ ω keplerDot := by
  rw [funext keplerDot_eq_coords]
  exact (((contDiff_qCoord_kepler 0).mul (contDiff_pCoord_kepler 0)).add
    ((contDiff_qCoord_kepler 1).mul (contDiff_pCoord_kepler 1))).add
    ((contDiff_qCoord_kepler 2).mul (contDiff_pCoord_kepler 2))

/-- `keplerDot` is invariant under coordinate sign reflections `signReflect b`. -/
@[simp]
theorem keplerDot_signReflect (b : Fin 3 → Bool) (z : Phase3) :
    keplerDot (signReflect b z) = keplerDot z := signReflect_inner_fst_snd b z

/-- Divided radial scalar `(x p_x + y p_y + z p_z) / q_a` appearing in Section 4. -/
def keplerDotDiv (a : Fin 3) (z : Phase3) : ℝ := keplerDot z / z.1 a

/-- Definitional formula for `keplerDotDiv`. -/
theorem keplerDotDiv_def (a : Fin 3) (z : Phase3) :
    keplerDotDiv a z = keplerDot z / z.1 a := by rfl

/-- Frequency factor `λ_a = 1 / q_a^2` (Section 4.1). -/
def keplerLam (a : Fin 3) (z : Phase3) : ℝ := 1 / z.1 a ^ 2

/-- Definitional formula for `keplerLam`. -/
theorem keplerLam_def (a : Fin 3) (z : Phase3) : keplerLam a z = 1 / z.1 a ^ 2 := by rfl

/-- Fréchet derivative of `keplerDotDiv a` when `q_a ≠ 0`. -/
theorem hasFDerivAt_keplerDotDiv (a : Fin 3) {z : Phase3} (ha : z.1 a ≠ 0) :
    HasFDerivAt (keplerDotDiv a)
      ((innerSL ℝ ((1 / z.1 a) • z.2 + (-(keplerDot z / z.1 a ^ 2)) • e3 a)).coprod
        (innerSL ℝ ((1 / z.1 a) • z.1))) z := by
  have hfun : keplerDotDiv a = fun y ↦ keplerDot y * (y.1 a)⁻¹ := by
    ext y; rw [keplerDotDiv_def, div_eq_mul_inv]
  rw [hfun]
  have hinv := (hasDerivAt_inv ha).comp_hasFDerivAt z (hasFDerivAt_qCoord a z)
  refine ((hasFDerivAt_keplerDot z).mul hinv).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    zero_apply, add_zero, smul_eq_mul, inner_add_left, inner_smul_left, inner_e3_left,
    conj_trivial, Function.comp_apply]
  field_simp [ha]; ring

/-- `keplerDotDiv a` is real-analytic (`C^ω`) on `keplerOctantDomain`. -/
theorem contDiffOn_keplerDotDiv (a : Fin 3) :
    ContDiffOn ℝ ω (keplerDotDiv a) keplerOctantDomain :=
  contDiff_keplerDot.contDiffOn.div (contDiff_qCoord_kepler a).contDiffOn
    fun _ hz ↦ keplerOctantDomain_coord_ne_zero hz a

/-- First Runge–Lenz-related function `R_x` (Eq. (40)). -/
def keplerRLx (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) : ℝ :=
  (angMom 1 z * z.2 2 - angMom 2 z * z.2 1) -
    z.1 0 * (k₁ / ‖z.1‖ + 2 * k₂ / z.1 0 ^ 2 + 2 * k₃ / z.1 1 ^ 2 + 2 * k₄ / z.1 2 ^ 2)

/-- Second Runge–Lenz-related function `R_y` (Eq. (40)). -/
def keplerRLy (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) : ℝ :=
  (angMom 2 z * z.2 0 - angMom 0 z * z.2 2) -
    z.1 1 * (k₁ / ‖z.1‖ + 2 * k₂ / z.1 0 ^ 2 + 2 * k₃ / z.1 1 ^ 2 + 2 * k₄ / z.1 2 ^ 2)

/-- Third Runge–Lenz-related function `R_z` (Eq. (40)). -/
def keplerRLz (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) : ℝ :=
  (angMom 0 z * z.2 1 - angMom 1 z * z.2 0) -
    z.1 2 * (k₁ / ‖z.1‖ + 2 * k₂ / z.1 0 ^ 2 + 2 * k₃ / z.1 1 ^ 2 + 2 * k₄ / z.1 2 ^ 2)

/-- Indexed Runge–Lenz-related function `R_a` (`a = 0, 1, 2` for `x, y, z`) from Eq. (40). -/
def keplerRL (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) (z : Phase3) : ℝ :=
  match a with
  | 0 => keplerRLx k₁ k₂ k₃ k₄ z
  | 1 => keplerRLy k₁ k₂ k₃ k₄ z
  | 2 => keplerRLz k₁ k₂ k₃ k₄ z

/-- `keplerRL ... 0 = keplerRLx`. -/
@[simp] theorem keplerRL_zero (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) :
    keplerRL k₁ k₂ k₃ k₄ 0 z = keplerRLx k₁ k₂ k₃ k₄ z := by rfl

/-- `keplerRL ... 1 = keplerRLy`. -/
@[simp] theorem keplerRL_one (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) :
    keplerRL k₁ k₂ k₃ k₄ 1 z = keplerRLy k₁ k₂ k₃ k₄ z := by rfl

/-- `keplerRL ... 2 = keplerRLz`. -/
@[simp] theorem keplerRL_two (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) :
    keplerRL k₁ k₂ k₃ k₄ 2 z = keplerRLz k₁ k₂ k₃ k₄ z := by rfl

/-- Uniform algebraic identity `R_a = p_a (q · p) - 2 q_a H_{K234} + k_1 q_a / ‖q‖`. -/
theorem keplerRL_eq (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) (z : Phase3) :
    keplerRL k₁ k₂ k₃ k₄ a z =
      z.2 a * keplerDot z - 2 * z.1 a * hamK234Kepler k₁ k₂ k₃ k₄ z + k₁ * z.1 a / ‖z.1‖ := by
  match a with
  | 0 =>
    simp only [keplerRL_zero, keplerRLx, angMom_one, angMom_two, keplerDot_eq_coords,
      hamK234Kepler_def, norm_sq_eq_coords]; ring
  | 1 =>
    simp only [keplerRL_one, keplerRLy, angMom_zero, angMom_two, keplerDot_eq_coords,
      hamK234Kepler_def, norm_sq_eq_coords]; ring
  | 2 =>
    simp only [keplerRL_two, keplerRLz, angMom_zero, angMom_one, keplerDot_eq_coords,
      hamK234Kepler_def, norm_sq_eq_coords]; ring

/-- Position gradient of `keplerRL k₁ k₂ k₃ k₄ a`. -/
def keplerRLGradQ (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) (z : Phase3) : E3 :=
  z.2 a • z.2 + (-2 * hamK234Kepler k₁ k₂ k₃ k₄ z + k₁ / ‖z.1‖) • e3 a +
    (-2 * z.1 a) • keplerHamK234GradQ k₁ k₂ k₃ k₄ z + (-k₁ * z.1 a / ‖z.1‖ ^ 3) • z.1

/-- Momentum gradient of `keplerRL k₁ k₂ k₃ k₄ a`. -/
def keplerRLGradP (a : Fin 3) (z : Phase3) : E3 :=
  keplerDot z • e3 a + z.2 a • z.1 + (-2 * z.1 a) • z.2

/-- Definitional formula for `keplerRLGradP`. -/
theorem keplerRLGradP_def (a : Fin 3) (z : Phase3) :
    keplerRLGradP a z = keplerDot z • e3 a + z.2 a • z.1 + (-2 * z.1 a) • z.2 := by rfl

/-- Fréchet derivative of `keplerRL k₁ k₂ k₃ k₄ a` at any point of `keplerOctantDomain`. -/
theorem hasFDerivAt_keplerRL (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) {z : Phase3}
    (hz : z ∈ keplerOctantDomain) :
    HasFDerivAt (keplerRL k₁ k₂ k₃ k₄ a)
      ((innerSL ℝ (keplerRLGradQ k₁ k₂ k₃ k₄ a z)).coprod (innerSL ℝ (keplerRLGradP a z))) z := by
  have hfun : keplerRL k₁ k₂ k₃ k₄ a = fun y ↦
      y.2 a * keplerDot y - 2 * y.1 a * hamK234Kepler k₁ k₂ k₃ k₄ y + y.1 a * (k₁ / ‖y.1‖) := by
    ext y; rw [keplerRL_eq]; ring
  rw [hfun]
  have h1 := (hasFDerivAt_pCoord a z).mul (hasFDerivAt_keplerDot z)
  have h2 := ((hasFDerivAt_qCoord a z).const_mul (2 : ℝ)).mul
    (hasFDerivAt_hamK234Kepler k₁ k₂ k₃ k₄ hz)
  have h3 := (hasFDerivAt_qCoord a z).mul
    (hasFDerivAt_const_div_qNorm k₁ (keplerOctantDomain_fst_ne_zero hz))
  refine ((h1.sub h2).add h3).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coprod_apply,
    innerSL_apply_apply, zero_apply, inner_zero_left, add_zero, zero_add, smul_eq_mul,
    keplerRLGradQ, keplerRLGradP, inner_add_left, inner_smul_left, inner_e3_left, conj_trivial]
  ring

/-- `keplerRL k₁ k₂ k₃ k₄ a` is real-analytic (`C^ω`) on `keplerOctantDomain`. -/
theorem contDiffOn_keplerRL (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) :
    ContDiffOn ℝ ω (keplerRL k₁ k₂ k₃ k₄ a) keplerOctantDomain := by
  rw [funext (keplerRL_eq k₁ k₂ k₃ k₄ a)]
  have hqnorm : ContDiffOn ℝ ω (fun z : Phase3 ↦ ‖z.1‖) keplerOctantDomain :=
    (contDiffOn_norm_e3 (s := {q : E3 | q ≠ 0}) fun _ hq ↦ hq).comp
      (ContinuousLinearMap.fst ℝ E3 E3).contDiff.contDiffOn
      fun _ hz ↦ keplerOctantDomain_fst_ne_zero hz
  exact (((contDiff_pCoord_kepler a).contDiffOn.mul contDiff_keplerDot.contDiffOn).sub
    ((contDiffOn_const.mul (contDiff_qCoord_kepler a).contDiffOn).mul
      (contDiffOn_hamK234Kepler k₁ k₂ k₃ k₄))).add
    ((contDiffOn_const.mul (contDiff_qCoord_kepler a).contDiffOn).div hqnorm
      fun _ hz ↦ keplerOctantDomain_norm_ne_zero hz)

/-- `keplerRL k₁ k₂ k₃ k₄ a` transforms by `signCoord b a` under `signReflect b`. -/
theorem keplerRL_signReflect (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) (b : Fin 3 → Bool) (z : Phase3) :
    keplerRL k₁ k₂ k₃ k₄ a (signReflect b z) = signCoord b a * keplerRL k₁ k₂ k₃ k₄ a z := by
  simp only [keplerRL_eq, signReflect_fst, signReflect_snd, keplerDot_signReflect,
    hamK234Kepler_signReflect, signReflect_norm_fst]; ring

/-- Ambient coupled Poisson bracket `{R_a, H_{K234}} = 2 k_a λ_a ((q · p) / q_a)`
(Section 4.1). -/
theorem stdSymplecticForm_poissonBracket_keplerRL_ham (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) {z : Phase3}
    (hz : z ∈ keplerOctantDomain) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (keplerRL k₁ k₂ k₃ k₄ a) (hamK234Kepler k₁ k₂ k₃ k₄) z =
      2 * keplerCoeff k₂ k₃ k₄ a * keplerLam a z * keplerDotDiv a z := by
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_keplerRL k₁ k₂ k₃ k₄ a hz)
    (hasFDerivAt_hamK234Kepler k₁ k₂ k₃ k₄ hz)]
  simp only [keplerRLGradQ, keplerRLGradP, inner_add_left, inner_smul_left, inner_e3_left,
    conj_trivial, real_inner_self_eq_norm_sq]
  rw [keplerHamK234GradQ_apply k₁ k₂ k₃ k₄ z a, inner_fst_keplerHamK234GradQ k₁ k₂ k₃ k₄ hz,
    real_inner_comm (keplerHamK234GradQ k₁ k₂ k₃ k₄ z) z.2]
  simp only [hamK234Kepler, keplerDot_def, keplerLam_def, keplerDotDiv_def]
  field_simp [keplerOctantDomain_coord_ne_zero hz a, keplerOctantDomain_norm_ne_zero hz]; ring

/-- Ambient coupled Poisson bracket `{(q · p) / q_a, H_{K234}} = -λ_a R_a` (Section 4.1). -/
theorem stdSymplecticForm_poissonBracket_keplerDotDiv_ham (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3)
    {z : Phase3} (hz : z ∈ keplerOctantDomain) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (keplerDotDiv a) (hamK234Kepler k₁ k₂ k₃ k₄) z =
      -(keplerLam a z * keplerRL k₁ k₂ k₃ k₄ a z) := by
  have ha := keplerOctantDomain_coord_ne_zero hz a
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_keplerDotDiv a ha)
    (hasFDerivAt_hamK234Kepler k₁ k₂ k₃ k₄ hz)]
  simp only [inner_add_left, inner_smul_left, inner_e3_left, conj_trivial,
    real_inner_self_eq_norm_sq]
  rw [inner_fst_keplerHamK234GradQ k₁ k₂ k₃ k₄ hz, keplerRL_eq]
  simp only [hamK234Kepler, keplerLam_def]; field_simp [ha]; ring

/-- Manifold coupled Poisson bracket `{R_a, H_{K234}} = 2 k_a λ_a ((q · p) / q_a)` on
`keplerOctantDomain`. -/
theorem poissonBracket_keplerRL_ham (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) (z : keplerOctantDomain) :
    (Dynamics.stdSymplecticFormOn E3 keplerOctantDomain).poissonBracket
      (fun y : keplerOctantDomain ↦ keplerRL k₁ k₂ k₃ k₄ a y.1)
      (hamK234KeplerOn k₁ k₂ k₃ k₄) z =
      2 * keplerCoeff k₂ k₃ k₄ a * keplerLam a z.1 * keplerDotDiv a z.1 := by
  rw [keplerPB_ham_eq k₁ k₂ k₃ k₄ z (hasFDerivAt_keplerRL k₁ k₂ k₃ k₄ a z.2).differentiableAt]
  exact stdSymplecticForm_poissonBracket_keplerRL_ham k₁ k₂ k₃ k₄ a z.2

/-- Manifold coupled Poisson bracket `{(q · p) / q_a, H_{K234}} = -λ_a R_a` on
`keplerOctantDomain`. -/
theorem poissonBracket_keplerDotDiv_ham (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) (z : keplerOctantDomain) :
    (Dynamics.stdSymplecticFormOn E3 keplerOctantDomain).poissonBracket
      (fun y : keplerOctantDomain ↦ keplerDotDiv a y.1)
      (hamK234KeplerOn k₁ k₂ k₃ k₄) z =
      -(keplerLam a z.1 * keplerRL k₁ k₂ k₃ k₄ a z.1) := by
  rw [keplerPB_ham_eq k₁ k₂ k₃ k₄ z
    (hasFDerivAt_keplerDotDiv a (keplerOctantDomain_coord_ne_zero z.2 a)).differentiableAt]
  exact stdSymplecticForm_poissonBracket_keplerDotDiv_ham k₁ k₂ k₃ k₄ a z.2

/-- Explicit `x`-component bracket `{R_x, H_{K234}} = 2 k_2 λ_x ((q · p) / x)`. -/
theorem poissonBracket_keplerRLx_ham (k₁ k₂ k₃ k₄ : ℝ) (z : keplerOctantDomain) :
    (Dynamics.stdSymplecticFormOn E3 keplerOctantDomain).poissonBracket
      (fun y ↦ keplerRLx k₁ k₂ k₃ k₄ y.1) (hamK234KeplerOn k₁ k₂ k₃ k₄) z =
      2 * k₂ * keplerLam 0 z.1 * keplerDotDiv 0 z.1 := poissonBracket_keplerRL_ham k₁ k₂ k₃ k₄ 0 z
/-- Explicit `y`-component bracket `{R_y, H_{K234}} = 2 k_3 λ_y ((q · p) / y)`. -/
theorem poissonBracket_keplerRLy_ham (k₁ k₂ k₃ k₄ : ℝ) (z : keplerOctantDomain) :
    (Dynamics.stdSymplecticFormOn E3 keplerOctantDomain).poissonBracket
      (fun y ↦ keplerRLy k₁ k₂ k₃ k₄ y.1) (hamK234KeplerOn k₁ k₂ k₃ k₄) z =
      2 * k₃ * keplerLam 1 z.1 * keplerDotDiv 1 z.1 := poissonBracket_keplerRL_ham k₁ k₂ k₃ k₄ 1 z
/-- Explicit `z`-component bracket `{R_z, H_{K234}} = 2 k_4 λ_z ((q · p) / z)`. -/
theorem poissonBracket_keplerRLz_ham (k₁ k₂ k₃ k₄ : ℝ) (z : keplerOctantDomain) :
    (Dynamics.stdSymplecticFormOn E3 keplerOctantDomain).poissonBracket
      (fun y ↦ keplerRLz k₁ k₂ k₃ k₄ y.1) (hamK234KeplerOn k₁ k₂ k₃ k₄) z =
      2 * k₄ * keplerLam 2 z.1 * keplerDotDiv 2 z.1 := poissonBracket_keplerRL_ham k₁ k₂ k₃ k₄ 2 z
/-- Explicit `x`-component bracket `{(q · p) / x, H_{K234}} = -λ_x R_x`. -/
theorem poissonBracket_keplerDotDiv_x_ham (k₁ k₂ k₃ k₄ : ℝ) (z : keplerOctantDomain) :
    (Dynamics.stdSymplecticFormOn E3 keplerOctantDomain).poissonBracket
      (fun y ↦ keplerDotDiv 0 y.1) (hamK234KeplerOn k₁ k₂ k₃ k₄) z =
      -(keplerLam 0 z.1 * keplerRLx k₁ k₂ k₃ k₄ z.1) :=
  poissonBracket_keplerDotDiv_ham k₁ k₂ k₃ k₄ 0 z
/-- Explicit `y`-component bracket `{(q · p) / y, H_{K234}} = -λ_y R_y`. -/
theorem poissonBracket_keplerDotDiv_y_ham (k₁ k₂ k₃ k₄ : ℝ) (z : keplerOctantDomain) :
    (Dynamics.stdSymplecticFormOn E3 keplerOctantDomain).poissonBracket
      (fun y ↦ keplerDotDiv 1 y.1) (hamK234KeplerOn k₁ k₂ k₃ k₄) z =
      -(keplerLam 1 z.1 * keplerRLy k₁ k₂ k₃ k₄ z.1) :=
  poissonBracket_keplerDotDiv_ham k₁ k₂ k₃ k₄ 1 z
/-- Explicit `z`-component bracket `{(q · p) / z, H_{K234}} = -λ_z R_z`. -/
theorem poissonBracket_keplerDotDiv_z_ham (k₁ k₂ k₃ k₄ : ℝ) (z : keplerOctantDomain) :
    (Dynamics.stdSymplecticFormOn E3 keplerOctantDomain).poissonBracket
      (fun y ↦ keplerDotDiv 2 y.1) (hamK234KeplerOn k₁ k₂ k₃ k₄) z =
      -(keplerLam 2 z.1 * keplerRLz k₁ k₂ k₃ k₄ z.1) :=
  poissonBracket_keplerDotDiv_ham k₁ k₂ k₃ k₄ 2 z

/-- When `keplerCoeff k₂ k₃ k₄ a = 0`, `R_a` is a quadratic first integral of `hamK234KeplerOn`. -/
theorem isFirstIntegral_keplerRL_of_coeff_zero (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3)
    (h0 : keplerCoeff k₂ k₃ k₄ a = 0) :
    (Dynamics.stdSymplecticFormOn E3 keplerOctantDomain).IsFirstIntegral
      (hamK234KeplerOn k₁ k₂ k₃ k₄) (fun z ↦ keplerRL k₁ k₂ k₃ k₄ a z.1) := by
  rw [TauCeti.SmoothTwoForm.isFirstIntegral_iff]; intro z
  rw [poissonBracket_keplerRL_ham k₁ k₂ k₃ k₄ a z, h0]; ring

/-- Classical Runge–Lenz specialization (`k₂ = k₃ = k₄ = 0`): `R_x` reduces to the classical
Laplace–Runge–Lenz `x`-component `(J_2 p_z - J_3 p_y) - k_1 x / ‖q‖`. -/
theorem keplerRL_classical_x (k₁ : ℝ) (z : Phase3) :
    keplerRLx k₁ 0 0 0 z =
      (angMom 1 z * z.2 2 - angMom 2 z * z.2 1) - k₁ * z.1 0 / ‖z.1‖ := by
  simp only [keplerRLx]; ring

/-- In the classical Kepler case `k₂ = k₃ = k₄ = 0`, all three Runge–Lenz components `R_a` are
first integrals of `H_{K234}`. -/
theorem isFirstIntegral_keplerRL_classical (k₁ : ℝ) (a : Fin 3) :
    (Dynamics.stdSymplecticFormOn E3 keplerOctantDomain).IsFirstIntegral
      (hamK234KeplerOn k₁ 0 0 0) (fun z ↦ keplerRL k₁ 0 0 0 a z.1) :=
  isFirstIntegral_keplerRL_of_coeff_zero k₁ 0 0 0 a (by match a with | 0 | 1 | 2 => rfl)

end RungeLenzFunctions

/-! ### 4. Proposition 5: Complex Observables `M_a` -/

section Proposition5

/-- Complex observable `M_a = R_a + i √(2 k_j) ((q · p) / q_a)` on `keplerOctantDomain`
(Proposition 5). -/
def mKepler (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) (z : keplerOctantDomain) : ℂ :=
  ⟨keplerRL k₁ k₂ k₃ k₄ a z.1, Real.sqrt (2 * keplerCoeff k₂ k₃ k₄ a) * keplerDotDiv a z.1⟩

/-- Real part of `mKepler`. -/
@[simp] theorem mKepler_re (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) (z : keplerOctantDomain) :
    (mKepler k₁ k₂ k₃ k₄ a z).re = keplerRL k₁ k₂ k₃ k₄ a z.1 := by rfl
/-- Imaginary part of `mKepler`. -/
@[simp] theorem mKepler_im (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) (z : keplerOctantDomain) :
    (mKepler k₁ k₂ k₃ k₄ a z).im =
      Real.sqrt (2 * keplerCoeff k₂ k₃ k₄ a) * keplerDotDiv a z.1 := by rfl

/-- **Proposition 5 (uniform form).** For `0 ≤ keplerCoeff k₂ k₃ k₄ a`,
`{M_a, H_{K234}} = -i √(2 k_j) λ_a M_a`. -/
theorem prop5_complexPoissonBracket (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3)
    (hk : 0 ≤ keplerCoeff k₂ k₃ k₄ a) (z : keplerOctantDomain) :
    complexPoissonBracket keplerOctantDomain (mKepler k₁ k₂ k₃ k₄ a)
      (hamK234KeplerOn k₁ k₂ k₃ k₄) z =
      -Complex.I * ↑(Real.sqrt (2 * keplerCoeff k₂ k₃ k₄ a) * keplerLam a z.1) *
        mKepler k₁ k₂ k₃ k₄ a z := by
  have h := complexPoissonBracket_of_pair (Ω := keplerOctantDomain)
    (A := fun y : keplerOctantDomain ↦ keplerRL k₁ k₂ k₃ k₄ a y.1)
    (B := fun y : keplerOctantDomain ↦ keplerDotDiv a y.1)
    (H := hamK234KeplerOn k₁ k₂ k₃ k₄) (Λ := fun y : keplerOctantDomain ↦ keplerLam a y.1)
    (c := 2 * keplerCoeff k₂ k₃ k₄ a) (by linarith) z
    (poissonBracket_keplerRL_ham k₁ k₂ k₃ k₄ a z)
    (poissonBracket_keplerDotDiv_ham k₁ k₂ k₃ k₄ a z)
  rw [show mKepler k₁ k₂ k₃ k₄ a = fun y ↦
      ⟨keplerRL k₁ k₂ k₃ k₄ a y.1,
        Real.sqrt (2 * keplerCoeff k₂ k₃ k₄ a) * keplerDotDiv a y.1⟩ from rfl, h]
  push_cast; ring

/-- **Proposition 5 (`x`-component).** For `0 ≤ k₂`, `{M_x, H_{K234}} = -i √(2 k_2) λ_x M_x`. -/
theorem prop5_complexPoissonBracket_x (k₁ k₂ k₃ k₄ : ℝ) (hk : 0 ≤ k₂) (z : keplerOctantDomain) :
    complexPoissonBracket keplerOctantDomain (mKepler k₁ k₂ k₃ k₄ 0)
      (hamK234KeplerOn k₁ k₂ k₃ k₄) z =
      -Complex.I * ↑(Real.sqrt (2 * k₂) * keplerLam 0 z.1) * mKepler k₁ k₂ k₃ k₄ 0 z :=
  prop5_complexPoissonBracket k₁ k₂ k₃ k₄ 0 hk z
/-- **Proposition 5 (`y`-component).** For `0 ≤ k₃`, `{M_y, H_{K234}} = -i √(2 k_3) λ_y M_y`. -/
theorem prop5_complexPoissonBracket_y (k₁ k₂ k₃ k₄ : ℝ) (hk : 0 ≤ k₃) (z : keplerOctantDomain) :
    complexPoissonBracket keplerOctantDomain (mKepler k₁ k₂ k₃ k₄ 1)
      (hamK234KeplerOn k₁ k₂ k₃ k₄) z =
      -Complex.I * ↑(Real.sqrt (2 * k₃) * keplerLam 1 z.1) * mKepler k₁ k₂ k₃ k₄ 1 z :=
  prop5_complexPoissonBracket k₁ k₂ k₃ k₄ 1 hk z
/-- **Proposition 5 (`z`-component).** For `0 ≤ k₄`, `{M_z, H_{K234}} = -i √(2 k_4) λ_z M_z`. -/
theorem prop5_complexPoissonBracket_z (k₁ k₂ k₃ k₄ : ℝ) (hk : 0 ≤ k₄) (z : keplerOctantDomain) :
    complexPoissonBracket keplerOctantDomain (mKepler k₁ k₂ k₃ k₄ 2)
      (hamK234KeplerOn k₁ k₂ k₃ k₄) z =
      -Complex.I * ↑(Real.sqrt (2 * k₄) * keplerLam 2 z.1) * mKepler k₁ k₂ k₃ k₄ 2 z :=
  prop5_complexPoissonBracket k₁ k₂ k₃ k₄ 2 hk z

/-- Corollary of Proposition 5: `{M_a M_a^*, H_{K234}} = 0` for `0 ≤ keplerCoeff k₂ k₃ k₄ a`. -/
theorem prop5_complexPoissonBracket_mul_conj_zero (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3)
    (hk : 0 ≤ keplerCoeff k₂ k₃ k₄ a) (z : keplerOctantDomain) :
    complexPoissonBracket keplerOctantDomain
      (fun y ↦ mKepler k₁ k₂ k₃ k₄ a y * star (mKepler k₁ k₂ k₃ k₄ a y))
      (hamK234KeplerOn k₁ k₂ k₃ k₄) z = 0 := by
  have hre : MDifferentiableAt 𝓘(ℝ, Phase3) 𝓘(ℝ)
      (fun y : keplerOctantDomain ↦ (mKepler k₁ k₂ k₃ k₄ a y).re) z :=
    (contMDiff_on_open (contDiffOn_keplerRL k₁ k₂ k₃ k₄ a) z).mdifferentiableAt (by simp)
  have him : MDifferentiableAt 𝓘(ℝ, Phase3) 𝓘(ℝ)
      (fun y : keplerOctantDomain ↦ (mKepler k₁ k₂ k₃ k₄ a y).im) z :=
    (contMDiff_on_open (contDiffOn_const.mul (contDiffOn_keplerDotDiv a)) z).mdifferentiableAt
      (by simp)
  have hM : complexPoissonBracket keplerOctantDomain (mKepler k₁ k₂ k₃ k₄ a)
      (hamK234KeplerOn k₁ k₂ k₃ k₄) z =
      -(Complex.I * ↑(Real.sqrt (2 * keplerCoeff k₂ k₃ k₄ a) * keplerLam a z.1) *
        mKepler k₁ k₂ k₃ k₄ a z) := by
    rw [prop5_complexPoissonBracket k₁ k₂ k₃ k₄ a hk z]; ring
  exact complexPoissonBracket_mul_conj_zero
    (α := fun y : keplerOctantDomain ↦ Real.sqrt (2 * keplerCoeff k₂ k₃ k₄ a) * keplerLam a y.1)
    z hre him hre him hM hM

end Proposition5

/-! ### 5. Quartic Integrals `K_{4a}` and Proposition 6 (Eq. (41)) -/

section QuarticAndProposition6

/-- Indexed quartic first integral `K_{4a} = R_a^2 + (2 k_j / q_a^2) (q · p)^2` (Eq. (41)). -/
def k4Kepler (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) (z : Phase3) : ℝ :=
  keplerRL k₁ k₂ k₃ k₄ a z ^ 2 + 2 * keplerCoeff k₂ k₃ k₄ a / z.1 a ^ 2 * keplerDot z ^ 2

/-- Quartic first integral `K_{4x}` (Eq. (41)). -/
def k4xKepler (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) : ℝ := k4Kepler k₁ k₂ k₃ k₄ 0 z

/-- Quartic first integral `K_{4y}` (Eq. (41)). -/
def k4yKepler (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) : ℝ := k4Kepler k₁ k₂ k₃ k₄ 1 z

/-- Quartic first integral `K_{4z}` (Eq. (41)). -/
def k4zKepler (k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) : ℝ := k4Kepler k₁ k₂ k₃ k₄ 2 z

/-- For `0 ≤ keplerCoeff k₂ k₃ k₄ a`, `K_{4a} = |M_a|^2` on `keplerOctantDomain`. -/
theorem k4Kepler_eq_normSq_mKepler (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3)
    (hk : 0 ≤ keplerCoeff k₂ k₃ k₄ a) (z : keplerOctantDomain) :
    k4Kepler k₁ k₂ k₃ k₄ a z.1 = Complex.normSq (mKepler k₁ k₂ k₃ k₄ a z) := by
  simp only [k4Kepler, Complex.normSq_apply, mKepler_re, mKepler_im, keplerDotDiv_def]
  have hsq : Real.sqrt (2 * keplerCoeff k₂ k₃ k₄ a) * Real.sqrt (2 * keplerCoeff k₂ k₃ k₄ a) =
      2 * keplerCoeff k₂ k₃ k₄ a := Real.mul_self_sqrt (by linarith)
  have ha : z.1.1 a ≠ 0 := keplerOctantDomain_coord_ne_zero z.2 a
  rw [sq]; field_simp [ha]; nlinarith [hsq]

/-- `k4Kepler k₁ k₂ k₃ k₄ a` is real-analytic (`C^ω`) on `keplerOctantDomain`. -/
theorem contDiffOn_k4Kepler (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) :
    ContDiffOn ℝ ω (k4Kepler k₁ k₂ k₃ k₄ a) keplerOctantDomain :=
  ((contDiffOn_keplerRL k₁ k₂ k₃ k₄ a).pow 2).add
    ((contDiffOn_const.div ((contDiff_qCoord_kepler a).contDiffOn.pow 2)
      fun _ hz ↦ pow_ne_zero 2 (keplerOctantDomain_coord_ne_zero hz a)).mul
      (contDiff_keplerDot.contDiffOn.pow 2))

/-- `k4Kepler k₁ k₂ k₃ k₄ a` is invariant under every coordinate sign reflection `signReflect b`. -/
theorem k4Kepler_signReflect (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) (b : Fin 3 → Bool) (z : Phase3) :
    k4Kepler k₁ k₂ k₃ k₄ a (signReflect b z) = k4Kepler k₁ k₂ k₃ k₄ a z := by
  simp only [k4Kepler, keplerRL_signReflect, signReflect_fst, keplerDot_signReflect,
    mul_pow, signCoord_sq, one_mul]

/-- Each quartic observable `K_{4a}` (`a = 0, 1, 2`) is a first integral of `H_{K234}` on
`keplerOctantDomain` for **all** real parameters `k₁, k₂, k₃, k₄ : ℝ`. -/
theorem isFirstIntegral_k4Kepler (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) :
    (Dynamics.stdSymplecticFormOn E3 keplerOctantDomain).IsFirstIntegral
      (hamK234KeplerOn k₁ k₂ k₃ k₄) (fun z ↦ k4Kepler k₁ k₂ k₃ k₄ a z.1) := by
  have heq : (fun z : keplerOctantDomain ↦ k4Kepler k₁ k₂ k₃ k₄ a z.1) =
      fun z ↦ keplerRL k₁ k₂ k₃ k₄ a z.1 ^ 2 +
        (2 * keplerCoeff k₂ k₃ k₄ a) * keplerDotDiv a z.1 ^ 2 := by
    ext z; simp only [k4Kepler, keplerDotDiv_def, div_pow]; ring
  rw [heq]
  exact Dynamics.isFirstIntegral_sq_add_mul_sq (2 * keplerCoeff k₂ k₃ k₄ a)
    (contMDiff_on_open (contDiffOn_keplerRL k₁ k₂ k₃ k₄ a))
    (contMDiff_on_open (contDiffOn_keplerDotDiv a))
    (poissonBracket_keplerRL_ham k₁ k₂ k₃ k₄ a)
    (poissonBracket_keplerDotDiv_ham k₁ k₂ k₃ k₄ a)

/-- `K_{4x}` is a first integral of `H_{K234}` for all `k₁, k₂, k₃, k₄ : ℝ`. -/
theorem isFirstIntegral_k4xKepler (k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 keplerOctantDomain).IsFirstIntegral
      (hamK234KeplerOn k₁ k₂ k₃ k₄) (fun z ↦ k4xKepler k₁ k₂ k₃ k₄ z.1) :=
  isFirstIntegral_k4Kepler k₁ k₂ k₃ k₄ 0

/-- `K_{4y}` is a first integral of `H_{K234}` for all `k₁, k₂, k₃, k₄ : ℝ`. -/
theorem isFirstIntegral_k4yKepler (k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 keplerOctantDomain).IsFirstIntegral
      (hamK234KeplerOn k₁ k₂ k₃ k₄) (fun z ↦ k4yKepler k₁ k₂ k₃ k₄ z.1) :=
  isFirstIntegral_k4Kepler k₁ k₂ k₃ k₄ 1

/-- `K_{4z}` is a first integral of `H_{K234}` for all `k₁, k₂, k₃, k₄ : ℝ`. -/
theorem isFirstIntegral_k4zKepler (k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 keplerOctantDomain).IsFirstIntegral
      (hamK234KeplerOn k₁ k₂ k₃ k₄) (fun z ↦ k4zKepler k₁ k₂ k₃ k₄ z.1) :=
  isFirstIntegral_k4Kepler k₁ k₂ k₃ k₄ 2

/-- Fréchet derivative of `k4Kepler k₁ k₂ k₃ k₄ a` at any point of `keplerOctantDomain`. -/
theorem hasFDerivAt_k4Kepler (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) {z : Phase3}
    (hz : z ∈ keplerOctantDomain) :
    let c := 2 * keplerCoeff k₂ k₃ k₄ a
    HasFDerivAt (k4Kepler k₁ k₂ k₃ k₄ a)
      ((innerSL ℝ ((2 * keplerRL k₁ k₂ k₃ k₄ a z) • keplerRLGradQ k₁ k₂ k₃ k₄ a z +
          (2 * c * keplerDotDiv a z / z.1 a) • z.2 +
          (-(2 * c * keplerDotDiv a z * keplerDot z / z.1 a ^ 2)) • e3 a)).coprod
       (innerSL ℝ ((2 * keplerRL k₁ k₂ k₃ k₄ a z) • keplerRLGradP a z +
          (2 * c * keplerDotDiv a z / z.1 a) • z.1))) z := by
  intro c
  have hfun : k4Kepler k₁ k₂ k₃ k₄ a =
      fun y ↦ keplerRL k₁ k₂ k₃ k₄ a y ^ 2 + c * keplerDotDiv a y ^ 2 := by
    ext y; simp only [k4Kepler, keplerDotDiv_def, div_pow, c]; ring
  rw [hfun]
  have h1 := (hasFDerivAt_keplerRL k₁ k₂ k₃ k₄ a hz).pow 2
  have h2 :=
    ((hasFDerivAt_keplerDotDiv a (keplerOctantDomain_coord_ne_zero hz a)).pow 2).const_mul c
  refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, inner_add_left, inner_smul_left, inner_e3_left, conj_trivial]
  ring

/-- Leading 5×5 Jacobian matrix for `(H_{K234}, K_{J1}+K_{J2}+K_{J3}, K_{J1}, K_{J2}, K_{4a})` at
`q₀ = (1, 2, 2)`, `p₀ = (1, 3, 5)` with test directions `(p_x, p_y, p_z, x, y)`. -/
def keplerEucLeadMatrix (a : Fin 3) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![
    ![1, 3, 5, 0, 0], ![-16, -14, 22, 36, 38], ![0, -16, 16, 0, 40], ![-12, 0, 6, 30, 0],
    match a with
    | 0 => ![-576, 144, 288, 1224, -108]
    | 1 => ![38, -418, 532, -114, 988]
    | 2 => ![30, -60, 210, 150, 450]]

/-- Definitional formula for `keplerEucLeadMatrix`. -/
theorem keplerEucLeadMatrix_def (a : Fin 3) :
    keplerEucLeadMatrix a = Matrix.of ![
      ![(1 : ℝ), 3, 5, 0, 0], ![-16, -14, 22, 36, 38], ![0, -16, 16, 0, 40], ![-12, 0, 6, 30, 0],
      match a with
      | 0 => ![-576, 144, 288, 1224, -108]
      | 1 => ![38, -418, 532, -114, 988]
      | 2 => ![30, -60, 210, 150, 450]] := by rfl

/-- The leading 5×5 Euclidean Jacobian matrix `keplerEucLeadMatrix a` is nonsingular for all
`a : Fin 3` (its determinants are `-449280`, `-1422720`, and `1872000` for `a = 0, 1, 2`). -/
theorem keplerEucLeadMatrix_det_ne_zero (a : Fin 3) : (keplerEucLeadMatrix a).det ≠ 0 := by
  by_contra hdet
  obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have h0 := congrFun hv 0; have h1 := congrFun hv 1; have h2 := congrFun hv 2
  have h3 := congrFun hv 3; have h4 := congrFun hv 4
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, keplerEucLeadMatrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at h0 h1 h2 h3 h4
  have hall : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 4 = 0 := by
    match a with
    | 0 | 1 | 2 =>
      dsimp at h4; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  apply hv_ne; ext i; match i with
  | 0 => exact hall.1 | 1 => exact hall.2.1 | 2 => exact hall.2.2.1
  | 3 => exact hall.2.2.2.1 | 4 => exact hall.2.2.2.2

/-- Transfer dense regularity from an indexed `Fin 5 → ℝ` map to `Dynamics.joinIntegrals F G`
on an open domain `Ω ⊆ Phase3`. -/
theorem dense_joinIntegrals_of_fin5 {Ω : TopologicalSpace.Opens Phase3}
    {F : Ω → Fin 3 → ℝ} {G : Ω → Fin 2 → ℝ} {F₅₀ : Phase3 → Fin 5 → ℝ}
    (hF₅₀_cd : ContDiffOn ℝ ω F₅₀ Ω)
    (heq : ∀ z : Ω,
      (∀ i : Fin 3, F z i = F₅₀ z.1 (finSumFinEquiv (m := 3) (n := 2) (Sum.inl i))) ∧
      (∀ j : Fin 2, G z j = F₅₀ z.1 (finSumFinEquiv (m := 3) (n := 2) (Sum.inr j))))
    (hdense : Dense {z : Ω |
      TauCeti.IsRegularPoint 𝓘(ℝ, Phase3) 𝓘(ℝ, Fin 5 → ℝ) (fun y : Ω ↦ F₅₀ y.1) z}) :
    Dense {z : Ω |
      TauCeti.IsRegularPoint 𝓘(ℝ, Phase3) 𝓘(ℝ, Fin 3 ⊕ Fin 2 → ℝ)
        (Dynamics.joinIntegrals F G) z} := by
  refine hdense.mono fun z hz ↦ ?_
  rw [Set.mem_ofPred_eq, TauCeti.isRegularPoint_iff] at hz ⊢
  let e : (Fin 5 → ℝ) →L[ℝ] (Fin 3 ⊕ Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v s ↦ v (finSumFinEquiv (m := 3) (n := 2) s)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have he_surj : Function.Surjective e := fun y ↦
    ⟨fun i ↦ y ((finSumFinEquiv (m := 3) (n := 2)).symm i), by ext s; simp [e]⟩
  have hjoin_eq : Dynamics.joinIntegrals F G = e ∘ (fun y : Ω ↦ F₅₀ y.1) := by
    ext y (i | j)
    · exact (heq y).1 i
    · exact (heq y).2 j
  have hF₅_diff : MDifferentiableAt 𝓘(ℝ, Phase3) 𝓘(ℝ, Fin 5 → ℝ) (fun y : Ω ↦ F₅₀ y.1) z :=
    (contMDiff_on_open hF₅₀_cd z).mdifferentiableAt (by simp)
  rw [hjoin_eq, mfderiv_comp z (e.hasMFDerivAt.mdifferentiableAt) hF₅_diff,
    e.hasMFDerivAt.mfderiv]
  exact he_surj.comp hz

private lemma keplerRL_lead_row_snd (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) (t : ℝ) (j : Fin 3) :
    let q₀ : E3 := !₂[(1 : ℝ), 2, 2]; let p₀ : E3 := !₂[(1 : ℝ), 3, 5]
    let rL := p₀ a * ⟪q₀, p₀⟫ - q₀ a * ‖p₀‖ ^ 2
    let rC := -2 * q₀ a * potK234 k₁ k₂ k₃ k₄ q₀ + k₁ * q₀ a / ‖q₀‖
    let rp := ⟪q₀, p₀⟫ * e3 a j + p₀ a * q₀ j - 2 * q₀ a * p₀ j
    fderiv ℝ (k4Kepler k₁ k₂ k₃ k₄ a) (q₀, t • p₀) (0, e3 j) =
      Polynomial.eval t (Polynomial.C (2 * rL * rp) * Polynomial.X ^ 3 +
        Polynomial.C (2 * rC * rp +
          4 * keplerCoeff k₂ k₃ k₄ a * (⟪q₀, p₀⟫ / q₀ a ^ 2) * q₀ j) * Polynomial.X) := by
  intro q₀ p₀ rL rC rp
  have hz : (q₀, t • p₀) ∈ keplerOctantDomain := by simp [q₀]
  rw [(hasFDerivAt_k4Kepler k₁ k₂ k₃ k₄ a hz).fderiv]
  have hRL : keplerRL k₁ k₂ k₃ k₄ a (q₀, t • p₀) = rL * t ^ 2 + rC := by
    rw [keplerRL_eq]
    simp only [PiLp.smul_apply, smul_eq_mul, keplerDot_def, inner_smul_right, hamK234Kepler,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, rL, rC]; ring
  have hdot : keplerDot (q₀, t • p₀) = ⟪q₀, p₀⟫ * t := by
    simp only [keplerDot_def, inner_smul_right]; ring
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_right, zero_add,
    inner_add_left, inner_smul_left, keplerRLGradP, inner_e3_right, e3_apply, PiLp.smul_apply,
    smul_eq_mul, conj_trivial, keplerDotDiv_def, hRL, hdot, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, rp]
  field_simp [keplerOctantDomain_coord_ne_zero hz a]; ring

private lemma keplerRL_lead_row_fst (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) (t : ℝ) (j : Fin 3) :
    let q₀ : E3 := !₂[(1 : ℝ), 2, 2]; let p₀ : E3 := !₂[(1 : ℝ), 3, 5]
    let rL := p₀ a * ⟪q₀, p₀⟫ - q₀ a * ‖p₀‖ ^ 2
    let rC := -2 * q₀ a * potK234 k₁ k₂ k₃ k₄ q₀ + k₁ * q₀ a / ‖q₀‖
    let rqL := p₀ a * p₀ j - ‖p₀‖ ^ 2 * e3 a j
    let rqC := (-2 * potK234 k₁ k₂ k₃ k₄ q₀ + k₁ / ‖q₀‖) * e3 a j -
      2 * q₀ a * keplerHamK234GradQ k₁ k₂ k₃ k₄ (q₀, 0) j - k₁ * q₀ a / ‖q₀‖ ^ 3 * q₀ j
    let dC := 4 * keplerCoeff k₂ k₃ k₄ a * (⟪q₀, p₀⟫ / q₀ a ^ 2) * p₀ j -
      4 * keplerCoeff k₂ k₃ k₄ a * (⟪q₀, p₀⟫ ^ 2 / q₀ a ^ 3) * e3 a j
    fderiv ℝ (k4Kepler k₁ k₂ k₃ k₄ a) (q₀, t • p₀) (e3 j, 0) =
      Polynomial.eval t (Polynomial.C (2 * rL * rqL) * Polynomial.X ^ 4 +
        Polynomial.C (2 * rL * rqC + 2 * rC * rqL + dC) * Polynomial.X ^ 2 +
        Polynomial.C (2 * rC * rqC)) := by
  intro q₀ p₀ rL rC rqL rqC dC
  have hz : (q₀, t • p₀) ∈ keplerOctantDomain := by simp [q₀]
  rw [(hasFDerivAt_k4Kepler k₁ k₂ k₃ k₄ a hz).fderiv]
  have hRL : keplerRL k₁ k₂ k₃ k₄ a (q₀, t • p₀) = rL * t ^ 2 + rC := by
    rw [keplerRL_eq]
    simp only [PiLp.smul_apply, smul_eq_mul, keplerDot_def, inner_smul_right, hamK234Kepler,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, rL, rC]; ring
  have hdot : keplerDot (q₀, t • p₀) = ⟪q₀, p₀⟫ * t := by
    simp only [keplerDot_def, inner_smul_right]; ring
  have hham : hamK234Kepler k₁ k₂ k₃ k₄ (q₀, t • p₀) =
      (1 / 2 : ℝ) * ‖p₀‖ ^ 2 * t ^ 2 + potK234 k₁ k₂ k₃ k₄ q₀ := by
    simp only [hamK234Kepler, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hgrad : keplerHamK234GradQ k₁ k₂ k₃ k₄ (q₀, t • p₀) =
      keplerHamK234GradQ k₁ k₂ k₃ k₄ (q₀, 0) := rfl
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_right, add_zero,
    inner_add_left, inner_smul_left, keplerRLGradQ, inner_e3_right, e3_apply, PiLp.smul_apply,
    smul_eq_mul, conj_trivial, keplerDotDiv_def, hRL, hdot, hgrad, hham, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, rqL, rqC, dC]
  field_simp [keplerOctantDomain_coord_ne_zero hz a]; ring

private lemma kepler_euc_lead_eval_row4 (a : Fin 3) (col : Fin 5) :
    let q₀ : E3 := !₂[(1 : ℝ), 2, 2]; let p₀ : E3 := !₂[(1 : ℝ), 3, 5]
    let rL := p₀ a * ⟪q₀, p₀⟫ - q₀ a * ‖p₀‖ ^ 2
    match col with
    | 0 => 2 * rL * (⟪q₀, p₀⟫ * e3 a 0 + p₀ a * q₀ 0 - 2 * q₀ a * p₀ 0) = keplerEucLeadMatrix a 4 0
    | 1 => 2 * rL * (⟪q₀, p₀⟫ * e3 a 1 + p₀ a * q₀ 1 - 2 * q₀ a * p₀ 1) = keplerEucLeadMatrix a 4 1
    | 2 => 2 * rL * (⟪q₀, p₀⟫ * e3 a 2 + p₀ a * q₀ 2 - 2 * q₀ a * p₀ 2) = keplerEucLeadMatrix a 4 2
    | 3 => 2 * rL * (p₀ a * p₀ 0 - ‖p₀‖ ^ 2 * e3 a 0) = keplerEucLeadMatrix a 4 3
    | 4 => 2 * rL * (p₀ a * p₀ 1 - ‖p₀‖ ^ 2 * e3 a 1) = keplerEucLeadMatrix a 4 4 := by
  intro q₀ p₀ rL
  have hdot : ⟪q₀, p₀⟫ = 17 := by rw [e3_inner_eq]; simp [q₀, p₀]; norm_num
  have hnorm : ‖p₀‖ ^ 2 = 35 := by rw [norm_sq_eq_coords]; simp [p₀]; norm_num
  dsimp only [rL]
  match col, a with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2
  | 3, 0 | 3, 1 | 3, 2 | 4, 0 | 4, 1 | 4, 2 =>
    simp only [hdot, hnorm, q₀, p₀, e3_apply, keplerEucLeadMatrix, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

/-- Additional pair of first integrals `(K_{J2}, K_{4a})` for maximal superintegrability of
`H_{K234}` (Proposition 6). -/
def keplerAdditionalIntegrals (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) (z : keplerOctantDomain) :
    Fin 2 → ℝ :=
  ![kj2 k₂ k₄ z.1, k4Kepler k₁ k₂ k₃ k₄ a z.1]

private lemma kepler_euc_exists_det_ne_zero (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) :
    let F₅₀ : Phase3 → Fin 5 → ℝ := fun z ↦
      ![hamK234Kepler k₁ k₂ k₃ k₄ z, kj1 k₃ k₄ z + kj2 k₂ k₄ z + kj3 k₂ k₃ z,
        kj1 k₃ k₄ z, kj2 k₂ k₄ z, k4Kepler k₁ k₂ k₃ k₄ a z]
    let w : Fin 5 → Phase3 := ![(0, e3 0), (0, e3 1), (0, e3 2), (e3 0, 0), (e3 1, 0)]
    ∃ t : ℝ, Matrix.det (fun i j : Fin 5 ↦
      fderiv ℝ F₅₀ (!₂[(1 : ℝ), 2, 2], t • !₂[(1 : ℝ), 3, 5]) (w j) i) ≠ 0 := by
  intro F₅₀ w
  let q₀ : E3 := !₂[(1 : ℝ), 2, 2]; let p₀ : E3 := !₂[(1 : ℝ), 3, 5]
  let hqG (j : Fin 3) := keplerHamK234GradQ k₁ k₂ k₃ k₄ (q₀, 0) j
  let rL := p₀ a * ⟪q₀, p₀⟫ - q₀ a * ‖p₀‖ ^ 2
  let rC := -2 * q₀ a * potK234 k₁ k₂ k₃ k₄ q₀ + k₁ * q₀ a / ‖q₀‖
  let rp (j : Fin 3) := ⟪q₀, p₀⟫ * e3 a j + p₀ a * q₀ j - 2 * q₀ a * p₀ j
  let rqL (j : Fin 3) := p₀ a * p₀ j - ‖p₀‖ ^ 2 * e3 a j
  let rqC (j : Fin 3) := (-2 * potK234 k₁ k₂ k₃ k₄ q₀ + k₁ / ‖q₀‖) * e3 a j -
    2 * q₀ a * hqG j - k₁ * q₀ a / ‖q₀‖ ^ 3 * q₀ j
  let dC (j : Fin 3) := 4 * keplerCoeff k₂ k₃ k₄ a * (⟪q₀, p₀⟫ / q₀ a ^ 2) * p₀ j -
    4 * keplerCoeff k₂ k₃ k₄ a * (⟪q₀, p₀⟫ ^ 2 / q₀ a ^ 3) * e3 a j
  let pSnd (j : Fin 3) := Polynomial.C (2 * rL * rp j) * Polynomial.X ^ 3 +
    Polynomial.C (2 * rC * rp j + 4 * keplerCoeff k₂ k₃ k₄ a * (⟪q₀, p₀⟫ / q₀ a ^ 2) * q₀ j) *
      Polynomial.X
  let pFst (j : Fin 3) := Polynomial.C (2 * rL * rqL j) * Polynomial.X ^ 4 +
    Polynomial.C (2 * rL * rqC j + 2 * rC * rqL j + dC j) * Polynomial.X ^ 2 +
    Polynomial.C (2 * rC * rqC j)
  let M : Matrix (Fin 5) (Fin 5) (Polynomial ℝ) := Matrix.of ![
    ![Polynomial.C (1 : ℝ) * Polynomial.X, Polynomial.C (3 : ℝ) * Polynomial.X,
      Polynomial.C (5 : ℝ) * Polynomial.X, Polynomial.C (hqG 0), Polynomial.C (hqG 1)],
    ![Polynomial.C (-16 : ℝ) * Polynomial.X, Polynomial.C (-14 : ℝ) * Polynomial.X,
      Polynomial.C (22 : ℝ) * Polynomial.X,
      Polynomial.C (36 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (angConstQ0 1 2 k₃ k₄ 0 + angConstQ0 0 2 k₂ k₄ 0 + angConstQ0 0 1 k₂ k₃ 0),
      Polynomial.C (38 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (angConstQ0 1 2 k₃ k₄ 1 + angConstQ0 0 2 k₂ k₄ 1 + angConstQ0 0 1 k₂ k₃ 1)],
    ![Polynomial.C (0 : ℝ) * Polynomial.X, Polynomial.C (-16 : ℝ) * Polynomial.X,
      Polynomial.C (16 : ℝ) * Polynomial.X,
      Polynomial.C (0 : ℝ) * Polynomial.X ^ 2 + Polynomial.C (angConstQ0 1 2 k₃ k₄ 0),
      Polynomial.C (40 : ℝ) * Polynomial.X ^ 2 + Polynomial.C (angConstQ0 1 2 k₃ k₄ 1)],
    ![Polynomial.C (-12 : ℝ) * Polynomial.X, Polynomial.C (0 : ℝ) * Polynomial.X,
      Polynomial.C (6 : ℝ) * Polynomial.X,
      Polynomial.C (30 : ℝ) * Polynomial.X ^ 2 + Polynomial.C (angConstQ0 0 2 k₂ k₄ 0),
      Polynomial.C (0 : ℝ) * Polynomial.X ^ 2 + Polynomial.C (angConstQ0 0 2 k₂ k₄ 1)],
    ![pSnd 0, pSnd 1, pSnd 2, pFst 0, pFst 1]]
  let rW : Fin 5 → ℕ := ![1, 1, 1, 1, 3]; let cW : Fin 5 → ℕ := ![0, 0, 0, 1, 1]
  have hdeg : ∀ (i j : Fin 5) (k : ℕ), rW i + cW j < k → (M i j).coeff k = 0 := by
    intro i j k hk; match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2
    | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 => exact coeff_lin_zero _ hk
    | 0, 3 | 0, 4 => exact coeff_C_zero _ (by dsimp [rW, cW] at hk; omega)
    | 1, 3 | 1, 4 | 2, 3 | 2, 4 | 3, 3 | 3, 4 => exact coeff_quad_zero _ _ hk
    | 4, 0 | 4, 1 | 4, 2 => exact coeff_cubic_zero _ _ hk
    | 4, 3 | 4, 4 => exact coeff_quartic_zero _ _ _ hk
  have hlead : (Matrix.of fun i j : Fin 5 ↦ (M i j).coeff (rW i + cW j)) =
      keplerEucLeadMatrix a := by
    ext i j; match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2
    | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 => exact coeff_lin_one _
    | 0, 3 | 0, 4 => exact coeff_C_zero _ (by decide)
    | 1, 3 | 1, 4 | 2, 3 | 2, 4 | 3, 3 | 3, 4 => exact coeff_quad_two _ _
    | 4, 0 => exact (coeff_cubic_three _ _).trans (kepler_euc_lead_eval_row4 a 0)
    | 4, 1 => exact (coeff_cubic_three _ _).trans (kepler_euc_lead_eval_row4 a 1)
    | 4, 2 => exact (coeff_cubic_three _ _).trans (kepler_euc_lead_eval_row4 a 2)
    | 4, 3 => exact (coeff_quartic_four _ _ _).trans (kepler_euc_lead_eval_row4 a 3)
    | 4, 4 => exact (coeff_quartic_four _ _ _).trans (kepler_euc_lead_eval_row4 a 4)
  obtain ⟨t, ht⟩ := Dynamics.exists_eval_det_ne_zero_of_weighted_lead_det_ne_zero 5
    rW cW M hdeg (by rw [hlead]; exact keplerEucLeadMatrix_det_ne_zero a)
  refine ⟨t, ?_⟩
  have hz : (q₀, t • p₀) ∈ keplerOctantDomain := by simp [q₀]
  have hdH := (hasFDerivAt_hamK234Kepler k₁ k₂ k₃ k₄ hz).differentiableAt
  have hd1 := diffAt_of_cd (contDiffOn_kj1_kepler k₃ k₄) hz
  have hd2 := diffAt_of_cd (contDiffOn_kj2_kepler k₂ k₄) hz
  have hd3 := diffAt_of_cd (contDiffOn_kj3_kepler k₂ k₃) hz
  have hd4 := (hasFDerivAt_k4Kepler k₁ k₂ k₃ k₄ a hz).differentiableAt
  have hdF : ∀ i : Fin 5, DifferentiableAt ℝ (fun y ↦ F₅₀ y i) (q₀, t • p₀) := by
    intro i; match i with
    | 0 => exact hdH | 1 => exact (hd1.fun_add hd2).fun_add hd3
    | 2 => exact hd1 | 3 => exact hd2 | 4 => exact hd4
  have hmat : (fun i j : Fin 5 ↦ fderiv ℝ F₅₀ (q₀, t • p₀) (w j) i) =
      M.map (Polynomial.evalRingHom t) := by
    ext i j; rw [fderiv_pi hdF, ContinuousLinearMap.pi_apply]
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 =>
      change fderiv ℝ (hamK234Kepler k₁ k₂ k₃ k₄) (q₀, t • p₀) (0, e3 _) = _
      rw [(hasFDerivAt_hamK234Kepler k₁ k₂ k₃ k₄ hz).fderiv]
      simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_right, zero_add,
        inner_e3_right, PiLp.smul_apply, smul_eq_mul, p₀, M, Matrix.map_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Polynomial.coe_evalRingHom,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring
    | 0, 3 | 0, 4 =>
      change fderiv ℝ (hamK234Kepler k₁ k₂ k₃ k₄) (q₀, t • p₀) (e3 _, 0) = _
      rw [(hasFDerivAt_hamK234Kepler k₁ k₂ k₃ k₄ hz).fderiv]
      simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_right, add_zero,
        inner_e3_right, hqG, M, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val, Polynomial.coe_evalRingHom, Polynomial.eval_C]; rfl
    | 1, 0 | 1, 1 | 1, 2 =>
      change fderiv ℝ (fun y ↦ kj1 k₃ k₄ y + kj2 k₂ k₄ y + kj3 k₂ k₃ y) (q₀, t • p₀) (0, e3 _) = _
      rw [fderiv_fun_add (hd1.fun_add hd2) hd3, fderiv_fun_add hd1 hd2, add_apply, add_apply,
        fderiv_kj1_snd_q0, fderiv_kj2_snd_q0, fderiv_kj3_snd_q0]
      simp only [M, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]; ring
    | 1, 3 | 1, 4 =>
      change fderiv ℝ (fun y ↦ kj1 k₃ k₄ y + kj2 k₂ k₄ y + kj3 k₂ k₃ y) (q₀, t • p₀) (e3 _, 0) = _
      rw [fderiv_fun_add (hd1.fun_add hd2) hd3, fderiv_fun_add hd1 hd2, add_apply, add_apply,
        fderiv_kj1_fst_q0, fderiv_kj2_fst_q0, fderiv_kj3_fst_q0]
      simp only [M, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; ring
    | 2, 0 => exact fderiv_kj1_snd_q0 k₃ k₄ t 0 | 2, 1 => exact fderiv_kj1_snd_q0 k₃ k₄ t 1
    | 2, 2 => exact fderiv_kj1_snd_q0 k₃ k₄ t 2 | 2, 3 => exact fderiv_kj1_fst_q0 k₃ k₄ t 0
    | 2, 4 => exact fderiv_kj1_fst_q0 k₃ k₄ t 1 | 3, 0 => exact fderiv_kj2_snd_q0 k₂ k₄ t 0
    | 3, 1 => exact fderiv_kj2_snd_q0 k₂ k₄ t 1 | 3, 2 => exact fderiv_kj2_snd_q0 k₂ k₄ t 2
    | 3, 3 => exact fderiv_kj2_fst_q0 k₂ k₄ t 0 | 3, 4 => exact fderiv_kj2_fst_q0 k₂ k₄ t 1
    | 4, 0 => exact keplerRL_lead_row_snd k₁ k₂ k₃ k₄ a t 0
    | 4, 1 => exact keplerRL_lead_row_snd k₁ k₂ k₃ k₄ a t 1
    | 4, 2 => exact keplerRL_lead_row_snd k₁ k₂ k₃ k₄ a t 2
    | 4, 3 => exact keplerRL_lead_row_fst k₁ k₂ k₃ k₄ a t 0
    | 4, 4 => exact keplerRL_lead_row_fst k₁ k₂ k₃ k₄ a t 1
  rw [hmat]; exact ht

/-- **Proposition 6 (maximal superintegrability of `H_{K234}`).** For all real parameters
`k₁, k₂, k₃, k₄ : ℝ` and every choice `a ∈ {0, 1, 2}` of quartic integral `K_{4a}`, the Euclidean
Kepler-related Hamiltonian `H_{K234}` is maximally superintegrable on `keplerOctantDomain` with
base involutive triple `(H_{K234}, K_{J1} + K_{J2} + K_{J3}, K_{J1})` and additional integrals
`(K_{J2}, K_{4a})`. -/
theorem prop6_isMaximallySuperintegrable (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) :
    Dynamics.IsMaximallySuperintegrable
      (Dynamics.stdSymplecticFormOn E3 keplerOctantDomain)
      (hamK234KeplerOn k₁ k₂ k₃ k₄)
      (keplerInvolutiveIntegrals k₁ k₂ k₃ k₄)
      (keplerAdditionalIntegrals k₁ k₂ k₃ k₄ a) := by
  let F₅₀ : Phase3 → Fin 5 → ℝ := fun z ↦
    ![hamK234Kepler k₁ k₂ k₃ k₄ z, kj1 k₃ k₄ z + kj2 k₂ k₄ z + kj3 k₂ k₃ z,
      kj1 k₃ k₄ z, kj2 k₂ k₄ z, k4Kepler k₁ k₂ k₃ k₄ a z]
  have hF₅₀_cd : ContDiffOn ℝ ω F₅₀ keplerOctantDomain := by
    refine contDiffOn_pi.2 fun i ↦ ?_
    match i with
    | 0 => exact contDiffOn_hamK234Kepler k₁ k₂ k₃ k₄
    | 1 =>
      exact ((contDiffOn_kj1_kepler k₃ k₄).add (contDiffOn_kj2_kepler k₂ k₄)).add
        (contDiffOn_kj3_kepler k₂ k₃)
    | 2 => exact contDiffOn_kj1_kepler k₃ k₄
    | 3 => exact contDiffOn_kj2_kepler k₂ k₄
    | 4 => exact contDiffOn_k4Kepler k₁ k₂ k₃ k₄ a
  let w : Fin 5 → Phase3 := ![(0, e3 0), (0, e3 1), (0, e3 2), (e3 0, 0), (e3 1, 0)]
  obtain ⟨t, ht⟩ := kepler_euc_exists_det_ne_zero k₁ k₂ k₃ k₄ a
  have hzt : (!₂[(1 : ℝ), 2, 2], t • !₂[(1 : ℝ), 3, 5]) ∈ keplerOctant (fun _ ↦ true) :=
    mem_octantPhaseSet_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp, trivial⟩
  have hdet_all : ∀ b : Fin 3 → Bool, ∃ z ∈ keplerOctant b,
      Matrix.det (fun i j : Fin 5 ↦ fderiv ℝ F₅₀ z (w j) i) ≠ 0 := by
    refine signReflect_fderiv_det_ne_zero (Ω := keplerOctantDomain) (P := fun _ ↦ True)
      F₅₀ hF₅₀_cd keplerOctant_subset (fun _ _ _ ↦ trivial)
      (fun _ _ ↦ 1) (fun _ _ ↦ one_ne_zero) ?_ w
      (fun b col ↦ ![signCoord b 0, signCoord b 1, signCoord b 2,
        signCoord b 0, signCoord b 1] col) ?_ ?_ hzt ht
    · intro b z r; match r with
      | 0 => simp [F₅₀, hamK234Kepler_signReflect]
      | 1 => simp [F₅₀, kj1_eq_centrifugalAng, kj2_eq_centrifugalAng, kj3_eq_centrifugalAng,
          centrifugalAng_signReflect]
      | 2 => simp [F₅₀, kj1_eq_centrifugalAng, centrifugalAng_signReflect]
      | 3 => simp [F₅₀, kj2_eq_centrifugalAng, centrifugalAng_signReflect]
      | 4 => simp [F₅₀, k4Kepler_signReflect]
    · intro b col; match col with
      | 0 => exact signReflect_snd_e3 b 0 | 1 => exact signReflect_snd_e3 b 1
      | 2 => exact signReflect_snd_e3 b 2 | 3 => exact signReflect_fst_e3 b 0
      | 4 => exact signReflect_fst_e3 b 1
    · intro b col; match col with | 0 | 1 | 2 | 3 | 4 => exact signCoord_ne_zero b _
  have hF₅_dense := Dynamics.dense_setOf_isRegularPoint_of_analytic keplerOctantDomain F₅₀ hF₅₀_cd
    (fun z : keplerOctantDomain ↦ F₅₀ z.1) (fun _ ↦ rfl) w keplerOctant isOpen_keplerOctant
    isPreconnected_keplerOctant keplerOctant_subset keplerOctantDomain_subset_iUnion hdet_all
  exact {
    integrable := isIntegrableSystem_kepler k₁ k₂ k₃ k₄
    contMDiff_hamiltonian := contMDiff_hamK234KeplerOn k₁ k₂ k₃ k₄
    isFirstIntegral_involutive := fun i ↦ by
      match i with
      | 0 =>
        rw [TauCeti.SmoothTwoForm.isFirstIntegral_iff]
        intro z; exact (Dynamics.stdSymplecticFormOn E3 keplerOctantDomain).poissonBracket_self _ z
      | 1 => exact isFirstIntegral_kjSum_kepler k₁ k₂ k₃ k₄
      | 2 => exact isFirstIntegral_kj1_kepler k₁ k₂ k₃ k₄
    contMDiff_additional := contMDiff_on_open
      (F := fun z : Phase3 ↦ ![kj2 k₂ k₄ z, k4Kepler k₁ k₂ k₃ k₄ a z])
      (by
        refine contDiffOn_pi.2 fun j ↦ ?_
        match j with
        | 0 => exact contDiffOn_kj2_kepler k₂ k₄
        | 1 => exact contDiffOn_k4Kepler k₁ k₂ k₃ k₄ a)
    isFirstIntegral_additional := fun j ↦ by
      match j with
      | 0 => exact isFirstIntegral_kj2_kepler k₁ k₂ k₃ k₄
      | 1 => exact isFirstIntegral_k4Kepler k₁ k₂ k₃ k₄ a
    dense_setOf_isRegularPoint := dense_joinIntegrals_of_fin5 hF₅₀_cd
      (fun _ ↦ ⟨fun i ↦ by match i with | 0 | 1 | 2 => rfl,
        fun j ↦ by match j with | 0 | 1 => rfl⟩)
      hF₅_dense
    card_additional_pos := by simp
    card_sum_eq := by simp
  }

end QuarticAndProposition6

end Papers.arxiv_2109_04937

end
