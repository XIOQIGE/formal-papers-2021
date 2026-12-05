module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tor Jonas Sjöstrand, Ferdi Aryasetiawan,
   "Magnon-phonon coupling from a crossing symmetric screened interaction", arXiv:2111.00908
   (v1), https://arxiv.org/abs/2111.00908. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2111_00908.FourVecScreening
public import Papers.arxiv_2111_00908.SchwingerFormalTheory
public import Papers.arxiv_2111_00908.Propagators

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Screened Collective Four-Point Interaction and Bethe-Salpeter Equations

Formalization of the Dyson resolvent variation (Sec. II.C), the screened collective four-point
interaction $\mathcal{W}$, the Hartree-Fock-plus-$\mathcal{W}$ induced potential, crossing symmetry
equivalence (Sec. II.E), and the interacting spin-flip susceptibility Bethe-Salpeter equation
(Sec. II.F) of Sjöstrand and Aryasetiawan (`arXiv:2111.00908v1`). All results in this module are
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2111.00908».fderiv_matrixInv_eq`,
  `Papers.«arxiv-2111.00908».fderiv_greenOfTotalField`,
  `Papers.«arxiv-2111.00908».jacobianFourPoint_greenOfTotalField`,
  `Papers.«arxiv-2111.00908».inducedFieldFromScreening_of_eom`: Dyson resolvent Fréchet
  derivative, free pair propagator Jacobian `\label{P1}` = `\label{P2}`, and derivation of the
  screening induced field `\label{inducedfield}` from the Schwinger equation of motion.
* `Papers.«arxiv-2111.00908».collectiveFourPointVertex`,
  `Papers.«arxiv-2111.00908».jacobianFourPoint_totalField_dyson`,
  `Papers.«arxiv-2111.00908».screenedCollectiveInteraction`,
  `Papers.«arxiv-2111.00908».invScreening_eq_one_add_screened_mul_pair`,
  `Papers.«arxiv-2111.00908».inducedFieldFromScreening_eq_correlatedInducedField`,
  `Papers.«arxiv-2111.00908».twoParticleGreenOfScreened`,
  `Papers.«arxiv-2111.00908».isCrossingSymmetric_iff_twoParticleGreen_antisymm`: collective
  vertex `\label{int}`, Dyson screening equation `\label{Sinv}`, screened collective interaction
  `\label{eqW}`, induced-field decomposition `\label{ind}`, and crossing symmetry `\label{crossW}`.
* `Papers.«arxiv-2111.00908».interactingSusceptibility`,
  `Papers.«arxiv-2111.00908».contractFourPoint`,
  `Papers.«arxiv-2111.00908».contract_interactingSusceptibility_eq_pauli`,
  `Papers.«arxiv-2111.00908».interactingSusceptibility_bse`,
  `Papers.«arxiv-2111.00908».IsSpinConservingFourPoint`,
  `Papers.«arxiv-2111.00908».betheSalpeter_spinFlip_sector`: interacting susceptibility
  `\label{firstR}`, Pauli contraction `\label{sjsj}`, spin-sector conservation, and the spin-flip
  Bethe-Salpeter equation `\label{eqgreat}`.

## Source correspondence

* `arXiv:2111.00908v1`, Sec. II.C (`\label{secc2}`): Dyson resolvent variation
  $\delta \mathcal{G} = -\mathcal{G} (\delta \mathcal{G}^{-1}) \mathcal{G}$ and induced field
  `\label{inducedfield}`.
* `arXiv:2111.00908v1`, Sec. II.E (`\label{sfi}`): collective four-point vertex `\label{int}`,
  free pair propagator `\label{P1}`–`\label{P2}`, screened collective interaction `\label{eqW}`,
  Dyson inverse screening `\label{Sinv}`, induced field decomposition `\label{ind}`, and crossing
  symmetry `\label{crossW}`.
* `arXiv:2111.00908v1`, Sec. II.F: interacting electron-hole propagator `\label{firstR}`, contracted
  susceptibility `\label{susc}` and `\label{sjsj}`, and spin-flip Bethe-Salpeter equation
  `\label{eqgreat}`.
-/

public section

namespace Papers.arxiv_2111_00908

open Matrix Complex
open scoped Matrix.Norms.Operator

/-! ### 1. Dyson Resolvent Fréchet Derivative and Induced Field (Sec. II.C) -/

private noncomputable def spinDensityTransposeCLM (X : Type*) [Fintype X] :
    TwoPointField X →L[ℂ] TwoPointField X :=
  LinearMap.mkContinuous spinDensityTransposeEquiv.toLinearMap (Fintype.card (X × Spin)) fun M ↦ by
    rw [Matrix.linfty_opNorm_def]
    simp only [LinearEquiv.coe_coe, spinDensityTransposeEquiv_apply, spinDensityOfGreen_apply]
    have hsup : ((Finset.univ : Finset (X × Spin)).sup fun i ↦ ∑ j : X × Spin, ‖M j i‖₊) ≤
        (Fintype.card (X × Spin) : NNReal) * ‖M‖₊ := by
      refine Finset.sup_le fun i _ ↦ ?_
      calc
        ∑ j : X × Spin, ‖M j i‖₊ ≤ ∑ _j : X × Spin, ‖M‖₊ :=
          Finset.sum_le_sum fun j _ ↦ Matrix.norm_apply_le_linfty_opNorm M j i
        _ = (Fintype.card (X × Spin) : NNReal) * ‖M‖₊ := by simp
    exact_mod_cast hsup

private lemma spinDensityTransposeCLM_apply {X : Type*} [Fintype X] (M : TwoPointField X) :
    spinDensityTransposeCLM X M = spinDensityOfGreen M :=
  spinDensityTransposeEquiv_apply M

private lemma differentiableAt_comp_spinDensity {X : Type*} [Finite X]
    {φindOfRho : TwoPointField X → TwoPointField X} {G : TwoPointField X}
    (hdiff : DifferentiableAt ℂ φindOfRho (spinDensityOfGreen G)) :
    DifferentiableAt ℂ (fun G' ↦ φindOfRho (spinDensityOfGreen G')) G := by
  let _ : Fintype X := Fintype.ofFinite X
  let L := spinDensityTransposeCLM X
  have hd : DifferentiableAt ℂ φindOfRho (L G) := by rwa [spinDensityTransposeCLM_apply]
  have hfun : (fun G' ↦ φindOfRho (spinDensityOfGreen G')) = fun G' ↦ φindOfRho (L G') :=
    funext fun G' ↦ congrArg φindOfRho (spinDensityTransposeCLM_apply G').symm
  rw [hfun]
  exact (hd.hasFDerivAt.comp G L.hasFDerivAt).differentiableAt

private lemma sum_pair2 {X : Type*} [Fintype X] (f : (X × Spin) → (X × Spin) → ℂ) :
    (∑ p₃ : X × Spin, ∑ p₄ : X × Spin, f p₃ p₄) =
      ∑ x₃ : X, ∑ x₄ : X, ∑ σ₃ : Spin, ∑ σ₄ : Spin, f (x₃, σ₃) (x₄, σ₄) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_comm

private lemma sum_spin2_x2 {X : Type*} [Fintype X] (f : Spin → Spin → X → X → ℂ) :
    (∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ x₅ : X, ∑ x₆ : X, f σ₃ σ₄ x₅ x₆) =
      ∑ x₅ : X, ∑ x₆ : X, ∑ σ₃ : Spin, ∑ σ₄ : Spin, f σ₃ σ₄ x₅ x₆ := by
  have h1 : ∀ σ₃ : Spin, (∑ σ₄ : Spin, ∑ x₅ : X, ∑ x₆ : X, f σ₃ σ₄ x₅ x₆) =
      ∑ x₅ : X, ∑ x₆ : X, ∑ σ₄ : Spin, f σ₃ σ₄ x₅ x₆ := fun σ₃ ↦ by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_pair4 {X : Type*} [Fintype X]
    (f : (X × Spin) → (X × Spin) → (X × Spin) → (X × Spin) → ℂ) :
    (∑ p₃ : X × Spin, ∑ p₄ : X × Spin, ∑ p₅ : X × Spin, ∑ p₆ : X × Spin, f p₃ p₄ p₅ p₆) =
      ∑ x₃ : X, ∑ x₄ : X, ∑ x₅ : X, ∑ x₆ : X,
        ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin,
          f (x₃, σ₃) (x₄, σ₄) (x₅, σ₅) (x₆, σ₆) := by
  simp_rw [sum_pair2 (X := X)]
  refine Finset.sum_congr rfl fun x₃ _ ↦ Finset.sum_congr rfl fun x₄ _ ↦ ?_
  exact sum_spin2_x2 fun σ₃ σ₄ x₅ x₆ ↦
    ∑ σ₅ : Spin, ∑ σ₆ : Spin, f (x₃, σ₃) (x₄, σ₄) (x₅, σ₅) (x₆, σ₆)

private lemma sum5_last_first {α β : Type*} [Fintype α] [AddCommMonoid β]
    (f : α → α → α → α → α → β) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e) = ∑ e, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d e := by
  have h4 : ∀ a b c : α, (∑ d, ∑ e, f a b c d e) = ∑ e, ∑ d, f a b c d e :=
    fun _ _ _ ↦ Finset.sum_comm
  simp_rw [h4]
  have h3 : ∀ a b : α, (∑ c, ∑ e, ∑ d, f a b c d e) = ∑ e, ∑ c, ∑ d, f a b c d e :=
    fun _ _ ↦ Finset.sum_comm
  simp_rw [h3]
  have h2 : ∀ a : α, (∑ b, ∑ e, ∑ c, ∑ d, f a b c d e) =
      ∑ e, ∑ b, ∑ c, ∑ d, f a b c d e := fun _ ↦ Finset.sum_comm
  simp_rw [h2]
  exact Finset.sum_comm

/-- Fréchet derivative of the matrix inverse $M(\psi)^{-1}$ at a point $\varphi$ where $M(\varphi)$
is invertible: $\delta (M^{-1}) = -M(\varphi)^{-1} (\delta M) M(\varphi)^{-1}$. -/
theorem fderiv_matrixInv_eq {n E : Type*} [Fintype n] [DecidableEq n]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : E → Matrix n n ℂ} {φ : E}
    (hM : DifferentiableAt ℂ M φ) (hU : IsUnit (M φ)) (δφ : E) :
    DifferentiableAt ℂ (fun ψ ↦ (M ψ)⁻¹) φ ∧
      fderiv ℂ (fun ψ ↦ (M ψ)⁻¹) φ δφ = -(M φ)⁻¹ * fderiv ℂ M φ δφ * (M φ)⁻¹ := by
  let u : (Matrix n n ℂ)ˣ := hU.unit
  have hu_val : (u : Matrix n n ℂ) = M φ := IsUnit.unit_spec hU
  have hu_inv : (↑u⁻¹ : Matrix n n ℂ) = (M φ)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu_val, Ring.inverse_unit]
  have hinv_eq : (fun A : Matrix n n ℂ ↦ A⁻¹) = Ring.inverse :=
    funext fun A ↦ Matrix.nonsing_inv_eq_ringInverse A
  have houter : HasFDerivAt (fun A : Matrix n n ℂ ↦ A⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℂ (Matrix n n ℂ) (↑u⁻¹ : Matrix n n ℂ)
        (↑u⁻¹ : Matrix n n ℂ)) (M φ) := by
    rw [hinv_eq, ← hu_val]
    exact hasFDerivAt_ringInverse u
  have hcomp := houter.comp φ hM.hasFDerivAt
  refine ⟨hcomp.differentiableAt, (DFunLike.congr_fun hcomp.fderiv δφ).trans ?_⟩
  change -((↑u⁻¹ : Matrix n n ℂ) * fderiv ℂ M φ δφ * (↑u⁻¹ : Matrix n n ℂ)) = _
  rw [hu_inv, ← neg_mul, ← neg_mul]

/-- Dyson resolvent variation $\delta \mathcal{G} = \mathcal{G} (\delta \varphi^{\mathrm{tot}})
\mathcal{G}$ obtained from $\delta \mathcal{G} = -\mathcal{G} (\delta \mathcal{G}^{-1})
\mathcal{G}$ and $\mathcal{G}^{-1}(\varphi^{\mathrm{tot}}) = \mathcal{G}_0^{-1} -
\varphi^{\mathrm{tot}}$ (Sec. II.C). -/
theorem fderiv_greenOfTotalField {X : Type*} [Fintype X] [DecidableEq X]
    (G₀inv : TwoPointField X) {φtot : TwoPointField X} (hU : IsUnit (G₀inv - φtot))
    (δφ : TwoPointField X) :
    DifferentiableAt ℂ (greenOfTotalField G₀inv) φtot ∧
      fderiv ℂ (greenOfTotalField G₀inv) φtot δφ =
        greenOfTotalField G₀inv φtot * δφ * greenOfTotalField G₀inv φtot := by
  let M : TwoPointField X → TwoPointField X := fun ψ ↦ G₀inv - ψ
  have hM_deriv := (hasFDerivAt_const (𝕜 := ℂ) G₀inv φtot).fun_sub (hasFDerivAt_id (𝕜 := ℂ) φtot)
  have hfun : greenOfTotalField G₀inv = fun ψ ↦ (M ψ)⁻¹ :=
    funext fun ψ ↦ greenOfTotalField_def G₀inv ψ
  rw [hfun]
  obtain ⟨hdiff, hf⟩ := fderiv_matrixInv_eq hM_deriv.differentiableAt hU δφ
  refine ⟨hdiff, hf.trans ?_⟩
  have hMf := (DFunLike.congr_fun hM_deriv.fderiv δφ).trans (zero_sub δφ)
  refine (congrArg (-(M φtot)⁻¹ * · * (M φtot)⁻¹) hMf).trans ?_
  change -(M φtot)⁻¹ * (-δφ) * (M φtot)⁻¹ = (M φtot)⁻¹ * δφ * (M φtot)⁻¹
  rw [neg_mul_neg]

private lemma mul_single_mul_apply {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) (p₁ p₂ p₃ p₄ : α) :
    (A * Matrix.single p₃ p₄ (1 : ℂ) * B) p₁ p₂ = A p₁ p₃ * B p₄ p₂ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single p₄]
  · rw [Matrix.mul_apply, Finset.sum_eq_single p₃]
    · simp [Matrix.single]
    · intro a _ ha; simp [Matrix.single, ha.symm]
    · simp
  · intro b _ hb
    have hrow : (A * Matrix.single p₃ p₄ (1 : ℂ)) p₁ b = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun a _ ↦ by simp [Matrix.single, hb.symm]
    rw [hrow, zero_mul]
  · simp

/-- The four-point Fréchet Jacobian of $\mathcal{G}(\varphi^{\mathrm{tot}})$ equals the free
electron-hole pair propagator $\mathcal{P}(\mathcal{G})$ (`\label{P2}`). -/
theorem jacobianFourPoint_greenOfTotalField {X : Type*} [Fintype X] [DecidableEq X]
    (G₀inv : TwoPointField X) {φtot : TwoPointField X} (hU : IsUnit (G₀inv - φtot)) :
    jacobianFourPoint (greenOfTotalField G₀inv) φtot =
      freePairPropagator (greenOfTotalField G₀inv φtot) := by
  ext ⟨p₁, p₂⟩ ⟨p₃, p₄⟩
  rw [jacobianFourPoint_apply, (fderiv_greenOfTotalField G₀inv hU _).2,
    freePairPropagator_apply, mul_single_mul_apply]

private lemma jacobianFourPoint_spinDensity_comp {X : Type*} [Finite X] [DecidableEq X]
    {F : TwoPointField X → TwoPointField X} {φ : TwoPointField X}
    (hF : DifferentiableAt ℂ F φ) (p₁ p₂ p₃ p₄ : X × Spin) :
    jacobianFourPoint (fun ψ ↦ spinDensityOfGreen (F ψ)) φ (p₂, p₁) (p₃, p₄) =
      jacobianFourPoint F φ (p₁, p₂) (p₃, p₄) := by
  let _ : Fintype X := Fintype.ofFinite X
  let L := spinDensityTransposeCLM X
  have hcomp : HasFDerivAt (fun ψ ↦ L (F ψ)) (L.comp (fderiv ℂ F φ)) φ :=
    L.hasFDerivAt.comp φ hF.hasFDerivAt
  have hfun : (fun ψ ↦ spinDensityOfGreen (F ψ)) = fun ψ ↦ L (F ψ) :=
    funext fun ψ ↦ (spinDensityTransposeCLM_apply (F ψ)).symm
  rw [jacobianFourPoint_apply, jacobianFourPoint_apply, hfun, hcomp.fderiv,
    ContinuousLinearMap.comp_apply, spinDensityTransposeCLM_apply, spinDensityOfGreen_apply]

/-- Equivalence between the spin-density definition `\label{P1}` of the free pair propagator
$\delta \varrho_{\sigma_2 \sigma_1}(2^+ 1) / \delta \varphi^{\mathrm{tot}}_{\sigma_3 \sigma_4}
(3^+ 4)$ and the Green's-function product `\label{P2}`. -/
theorem jacobianFourPoint_spinDensity_greenOfTotalField {X : Type*} [Fintype X] [DecidableEq X]
    (G₀inv : TwoPointField X) {φtot : TwoPointField X} (hU : IsUnit (G₀inv - φtot))
    (p₁ p₂ p₃ p₄ : X × Spin) :
    jacobianFourPoint (fun ψ ↦ spinDensityOfGreen (greenOfTotalField G₀inv ψ)) φtot
        (p₂, p₁) (p₃, p₄) =
      freePairPropagator (greenOfTotalField G₀inv φtot) (p₁, p₂) (p₃, p₄) := by
  have hdiff : DifferentiableAt ℂ (greenOfTotalField G₀inv) φtot :=
    (fderiv_greenOfTotalField G₀inv hU 0).1
  rw [jacobianFourPoint_spinDensity_comp hdiff, jacobianFourPoint_greenOfTotalField G₀inv hU]

private lemma sum_mul_ginv {α : Type*} [Fintype α] [DecidableEq α]
    (G Ginv : Matrix α α ℂ) (hGinv : G * Ginv = 1) (c : α → ℂ) (b : α) :
    (∑ q : α, (∑ a : α, c a * G a q) * Ginv q b) = c b := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (Finset.sum_eq_single b ?_ (by simp)).trans ?_
  · intro a _ ha
    have h : (∑ q : α, G a q * Ginv q b) = 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply, ha] using congrFun (congrFun hGinv a) b
    calc
      (∑ q : α, c a * G a q * Ginv q b) = c a * ∑ q : α, G a q * Ginv q b := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [h, mul_zero]
  · have h : (∑ q : α, G b q * Ginv q b) = 1 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hGinv b) b
    calc
      (∑ q : α, c b * G b q * Ginv q b) = c b * ∑ q : α, G b q * Ginv q b := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = c b := by rw [h, mul_one]

/-- Exact derivation of the induced potential `\label{inducedfield}` from the Schwinger equation
of motion `\label{eqomm}` combined with the two-particle variation identity `\label{eqG2}`,
by substituting $\mathcal{G}_0^{-1} - \varphi^{\mathrm{ext}} = \mathcal{G}^{-1} +
\varphi^{\mathrm{ind}}$, expanding $\delta \mathcal{G} / \delta \varphi^{\mathrm{ext}}$ via
`fderiv_greenOfTotalField`, and multiplying on the right by $\mathcal{G}^{-1}$. -/
theorem inducedFieldFromScreening_of_eom {X : Type*} [Fintype X] [DecidableEq X]
    (v : FourPointKernel X) (G₀inv : TwoPointField X)
    (φtot : TwoPointField X → TwoPointField X) (φext φind : TwoPointField X)
    (hfields : φtot φext = totalField φext φind)
    (hdiff : DifferentiableAt ℂ φtot φext)
    (hU : IsUnit (G₀inv - φtot φext))
    (heom : (G₀inv - φext) * greenOfTotalField G₀inv (φtot φext) =
      1 + Matrix.of fun p₁ p₂ ↦
        ∑ p₃ : X × Spin, ∑ p₄ : X × Spin, ∑ p₅ : X × Spin,
          v (p₁, p₃) (p₄, p₅) *
            (greenOfTotalField G₀inv (φtot φext) p₃ p₂ *
              greenOfTotalField G₀inv (φtot φext) p₄ p₅ -
              fderiv ℂ (fun ψ ↦ greenOfTotalField G₀inv (φtot ψ)) φext
                (Matrix.single p₅ p₄ 1) p₃ p₂)) :
    φind = inducedFieldFromScreening v (jacobianFourPoint φtot φext)
      (greenOfTotalField G₀inv (φtot φext)) := by
  set G := greenOfTotalField G₀inv (φtot φext)
  set Sinv := jacobianFourPoint φtot φext
  let K : TwoPointField X := Matrix.of fun p₁ p₂ ↦
    ∑ p₃, ∑ p₄, ∑ p₅, v (p₁, p₃) (p₄, p₅) * (G p₃ p₂ * G p₄ p₅ -
      fderiv ℂ (fun ψ ↦ greenOfTotalField G₀inv (φtot ψ)) φext (Matrix.single p₅ p₄ 1) p₃ p₂)
  have hsplit : (G₀inv - φext) * G = 1 + φind * G := by
    have hG0 : G₀inv - φext = (G₀inv - φtot φext) + φind := by
      rw [hfields, totalField_def]; abel
    rw [hG0, add_mul, mul_greenOfTotalField hU]
  have hK : φind * G = K := add_left_cancel (hsplit.symm.trans heom)
  have hmul_inv : φind = K * (G₀inv - φtot φext) := by
    calc
      φind = φind * (G * (G₀inv - φtot φext)) := by rw [greenOfTotalField_mul hU, mul_one]
      _ = (φind * G) * (G₀inv - φtot φext) := (Matrix.mul_assoc _ _ _).symm
      _ = K * (G₀inv - φtot φext) := by rw [hK]
  have hchain : ∀ p₅ p₄ p₃ p₈ : X × Spin,
      fderiv ℂ (fun ψ ↦ greenOfTotalField G₀inv (φtot ψ)) φext (Matrix.single p₅ p₄ 1) p₃ p₈ =
        ∑ p₆, ∑ p₇, G p₃ p₆ * Sinv (p₆, p₇) (p₅, p₄) * G p₇ p₈ := by
    intro p₅ p₄ p₃ p₈
    have hGdiff := (fderiv_greenOfTotalField G₀inv hU 0).1
    have hcomp : fderiv ℂ (greenOfTotalField G₀inv ∘ φtot) φext =
        (fderiv ℂ (greenOfTotalField G₀inv) (φtot φext)).comp (fderiv ℂ φtot φext) :=
      fderiv_comp φext hGdiff hdiff
    change fderiv ℂ (greenOfTotalField G₀inv ∘ φtot) φext (Matrix.single p₅ p₄ 1) p₃ p₈ = _
    rw [hcomp, ContinuousLinearMap.comp_apply, (fderiv_greenOfTotalField G₀inv hU _).2]
    change (G * fderiv ℂ φtot φext (Matrix.single p₅ p₄ 1) * G) p₃ p₈ = _
    rw [Matrix.mul_apply]
    have h1 : ∀ p₇ : X × Spin,
        (G * fderiv ℂ φtot φext (Matrix.single p₅ p₄ 1)) p₃ p₇ * G p₇ p₈ =
          ∑ p₆ : X × Spin, G p₃ p₆ * Sinv (p₆, p₇) (p₅, p₄) * G p₇ p₈ := by
      intro p₇
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p₆ _ ↦ ?_
      rw [← jacobianFourPoint_apply φtot φext p₆ p₇ p₅ p₄]
    refine (Finset.sum_congr rfl fun p₇ _ ↦ h1 p₇).trans Finset.sum_comm
  ext ⟨x₁, σ₁⟩ ⟨x₂, σ₂⟩
  rw [hmul_inv, Matrix.mul_apply, inducedFieldFromScreening_apply]
  let c₁ : X × Spin → ℂ := fun p₃ ↦ ∑ p₄, ∑ p₅, v ((x₁, σ₁), p₃) (p₄, p₅) * G p₄ p₅
  let c₂ : X × Spin → ℂ := fun p₇ ↦ ∑ p₃, ∑ p₄, ∑ p₅, ∑ p₆,
    v ((x₁, σ₁), p₃) (p₄, p₅) * G p₃ p₆ * Sinv (p₆, p₇) (p₅, p₄)
  have hKmul : ∀ q : X × Spin,
      K (x₁, σ₁) q * (G₀inv - φtot φext) q (x₂, σ₂) =
        (∑ p₃, c₁ p₃ * G p₃ q) * (G₀inv - φtot φext) q (x₂, σ₂) -
        (∑ p₇, c₂ p₇ * G p₇ q) * (G₀inv - φtot φext) q (x₂, σ₂) := by
    intro q
    rw [← sub_mul]
    refine congrArg (· * (G₀inv - φtot φext) q (x₂, σ₂)) ?_
    simp only [K, c₁, c₂, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, hchain,
      Finset.mul_sum, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [← sum5_last_first fun p₃ p₄ p₅ p₆ p₇ ↦
        v ((x₁, σ₁), p₃) (p₄, p₅) * G p₃ p₆ * Sinv (p₆, p₇) (p₅, p₄) * G p₇ q]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hKmul, Finset.sum_sub_distrib]
  rw [sum_mul_ginv G (G₀inv - φtot φext) (greenOfTotalField_mul hU) c₁ (x₂, σ₂),
    sum_mul_ginv G (G₀inv - φtot φext) (greenOfTotalField_mul hU) c₂ (x₂, σ₂)]
  congr 1
  · exact sum_pair2 fun p₄ p₅ ↦ v ((x₁, σ₁), (x₂, σ₂)) (p₄, p₅) * G p₄ p₅
  · exact sum_pair4 fun p₃ p₄ p₅ p₆ ↦
      v ((x₁, σ₁), p₃) (p₄, p₅) * G p₃ p₆ * Sinv (p₆, (x₂, σ₂)) (p₅, p₄)

/-! ### 2. Screened Collective Four-Point Interaction and Crossing Symmetry (Sec. II.E) -/

/-- Collective four-point interaction vertex
$\mathcal{V}^{\sigma_1 \sigma_2}_{\sigma_3 \sigma_4}(12, 34) =
\delta \varphi^{\mathrm{ind}}_{\sigma_1 \sigma_2}(1^+ 2) /
\delta \varrho_{\sigma_4 \sigma_3}(4^+ 3)$ (`\label{int}`). -/
noncomputable def collectiveFourPointVertex {X : Type*} [Finite X] [DecidableEq X]
    (φindOfRho : TwoPointField X → TwoPointField X) (ϱ : TwoPointField X) :
    FourPointKernel X :=
  let _ : Fintype X := Fintype.ofFinite X
  Matrix.of fun ⟨p₁, p₂⟩ ⟨p₃, p₄⟩ ↦
    fderiv ℂ φindOfRho ϱ (Matrix.single p₄ p₃ 1) p₁ p₂

theorem collectiveFourPointVertex_def {X : Type*} [Finite X] [DecidableEq X]
    (φindOfRho : TwoPointField X → TwoPointField X) (ϱ : TwoPointField X) :
    collectiveFourPointVertex φindOfRho ϱ =
      Matrix.of fun ⟨p₁, p₂⟩ ⟨p₃, p₄⟩ ↦
        fderiv ℂ φindOfRho ϱ (Matrix.single p₄ p₃ 1) p₁ p₂ :=
  (rfl)

@[simp]
theorem collectiveFourPointVertex_apply {X : Type*} [Finite X] [DecidableEq X]
    (φindOfRho : TwoPointField X → TwoPointField X) (ϱ : TwoPointField X)
    (p₁ p₂ p₃ p₄ : X × Spin) :
    collectiveFourPointVertex φindOfRho ϱ (p₁, p₂) (p₃, p₄) =
      fderiv ℂ φindOfRho ϱ (Matrix.single p₄ p₃ 1) p₁ p₂ :=
  (rfl)

/-- Under $\varrho_{\sigma_4 \sigma_3}(4, 3) = \mathcal{G}_{\sigma_3 \sigma_4}(3, 4)$
(`\label{n}`), `collectiveFourPointVertex` equals the four-point Jacobian of
$\varphi^{\mathrm{ind}}(\varrho(\mathcal{G}))$ with respect to $\mathcal{G}$. -/
theorem collectiveFourPointVertex_eq_jacobianFourPoint {X : Type*} [Finite X] [DecidableEq X]
    {φindOfRho : TwoPointField X → TwoPointField X} {G : TwoPointField X}
    (hdiff : DifferentiableAt ℂ φindOfRho (spinDensityOfGreen G)) :
    collectiveFourPointVertex φindOfRho (spinDensityOfGreen G) =
      jacobianFourPoint (fun G' ↦ φindOfRho (spinDensityOfGreen G')) G := by
  let _ : Fintype X := Fintype.ofFinite X
  let L := spinDensityTransposeCLM X
  have hd : DifferentiableAt ℂ φindOfRho (L G) := by rwa [spinDensityTransposeCLM_apply]
  have hcomp : HasFDerivAt (fun G' ↦ φindOfRho (L G'))
      ((fderiv ℂ φindOfRho (L G)).comp L) G :=
    hd.hasFDerivAt.comp G L.hasFDerivAt
  have hfun : (fun G' ↦ φindOfRho (spinDensityOfGreen G')) = fun G' ↦ φindOfRho (L G') :=
    funext fun G' ↦ congrArg φindOfRho (spinDensityTransposeCLM_apply G').symm
  ext ⟨p₁, p₂⟩ ⟨p₃, p₄⟩
  rw [collectiveFourPointVertex_apply, jacobianFourPoint_apply, hfun, hcomp.fderiv,
    ContinuousLinearMap.comp_apply, spinDensityTransposeCLM_apply, spinDensityTransposeCLM_apply]
  have hsingle : spinDensityOfGreen (Matrix.single p₃ p₄ (1 : ℂ)) = Matrix.single p₄ p₃ 1 := by
    ext a b
    simp only [spinDensityOfGreen_apply, Matrix.single_apply]
    by_cases h1 : p₄ = a <;> by_cases h2 : p₃ = b <;> simp [h1, h2]
  rw [hsingle]

/-- Dyson equation $\mathcal{S}^{-1} = 1 + \mathcal{V} \mathcal{P} \mathcal{S}^{-1}$ for the
inverse screening Jacobian $\mathcal{S}^{-1} = \delta \varphi^{\mathrm{tot}} /
\delta \varphi^{\mathrm{ext}}$ derived from $\varphi^{\mathrm{tot}}(\varphi^{\mathrm{ext}}) =
\varphi^{\mathrm{ext}} + \varphi^{\mathrm{ind}}(\varrho(\mathcal{G}(\varphi^{\mathrm{tot}})))$
(Sec. II.E). -/
theorem jacobianFourPoint_totalField_dyson {X : Type*} [Fintype X] [DecidableEq X]
    (G₀inv : TwoPointField X) (φindOfRho φtot : TwoPointField X → TwoPointField X)
    (φext : TwoPointField X)
    (hfields : ∀ ψ, φtot ψ =
      totalField ψ (φindOfRho (spinDensityOfGreen (greenOfTotalField G₀inv (φtot ψ)))))
    (hφtot : DifferentiableAt ℂ φtot φext)
    (hφind : DifferentiableAt ℂ φindOfRho
      (spinDensityOfGreen (greenOfTotalField G₀inv (φtot φext))))
    (hU : IsUnit (G₀inv - φtot φext)) :
    let G := greenOfTotalField G₀inv (φtot φext)
    let Sinv := jacobianFourPoint φtot φext
    let V := collectiveFourPointVertex φindOfRho (spinDensityOfGreen G)
    let P := freePairPropagator G
    Sinv = 1 + V * P * Sinv := by
  intro G Sinv V P
  let F : TwoPointField X → TwoPointField X := fun G' ↦ φindOfRho (spinDensityOfGreen G')
  let H : TwoPointField X → TwoPointField X := fun ψ ↦ greenOfTotalField G₀inv (φtot ψ)
  have hGdiff := (fderiv_greenOfTotalField G₀inv hU 0).1
  have hH : DifferentiableAt ℂ H φext := hGdiff.comp φext hφtot
  have hF : DifferentiableAt ℂ F (H φext) := differentiableAt_comp_spinDensity hφind
  have hφeq : φtot = fun ψ ↦ (id : TwoPointField X → TwoPointField X) ψ + (F ∘ H) ψ :=
    funext fun ψ ↦ (hfields ψ).trans (totalField_def _ _)
  have hadd : jacobianFourPoint φtot φext =
      jacobianFourPoint (id : TwoPointField X → TwoPointField X) φext +
        jacobianFourPoint (F ∘ H) φext := by
    conv_lhs => rw [hφeq]
    exact jacobianFourPoint_add differentiableAt_id (hF.comp φext hH)
  have hcomp1 := jacobianFourPoint_comp hF hH
  have hcomp2 : jacobianFourPoint H φext =
      jacobianFourPoint (greenOfTotalField G₀inv) (φtot φext) * jacobianFourPoint φtot φext :=
    jacobianFourPoint_comp hGdiff hφtot
  have hV : jacobianFourPoint F (H φext) = V :=
    (collectiveFourPointVertex_eq_jacobianFourPoint hφind).symm
  have hP := jacobianFourPoint_greenOfTotalField G₀inv hU
  calc
    Sinv = 1 + jacobianFourPoint (F ∘ H) φext := by simpa [Sinv, jacobianFourPoint_id] using hadd
    _ = 1 + V * (P * Sinv) := by rw [hcomp1, hcomp2, hV, hP]
    _ = 1 + V * P * Sinv := by rw [Matrix.mul_assoc]

/-- Screened collective four-point interaction $\mathcal{W} = \mathcal{S}^{-1} \mathcal{V}$
(`\label{eqW}`). -/
def screenedCollectiveInteraction {X : Type*} [Fintype X]
    (Sinv V : FourPointKernel X) : FourPointKernel X :=
  Sinv * V

theorem screenedCollectiveInteraction_def {X : Type*} [Fintype X]
    (Sinv V : FourPointKernel X) :
    screenedCollectiveInteraction Sinv V = Sinv * V :=
  (rfl)

@[simp]
theorem screenedCollectiveInteraction_apply {X : Type*} [Fintype X]
    (Sinv V : FourPointKernel X) (p₁ p₂ p₃ p₄ : X × Spin) :
    screenedCollectiveInteraction Sinv V (p₁, p₂) (p₃, p₄) =
      ∑ p₅ : X × Spin, ∑ p₆ : X × Spin, Sinv (p₁, p₂) (p₅, p₆) * V (p₅, p₆) (p₃, p₄) := by
  rw [screenedCollectiveInteraction_def, Matrix.mul_apply, Fintype.sum_prod_type]

/-- From the Dyson screening equation $\mathcal{S}^{-1} = 1 + \mathcal{V} \mathcal{P}
\mathcal{S}^{-1}$, finite-matrix commutativity of one-sided inverses (`mul_eq_one_comm`) yields
$\mathcal{S}^{-1} = 1 + \mathcal{W} \mathcal{P}$ (`\label{Sinv}`). -/
theorem invScreening_eq_one_add_screened_mul_pair {X : Type*} [Fintype X] [DecidableEq X]
    {Sinv V P : FourPointKernel X} (hDyson : Sinv = 1 + V * P * Sinv) :
    Sinv = 1 + screenedCollectiveInteraction Sinv V * P := by
  have hleft : (1 - V * P) * Sinv = 1 := by
    rw [sub_mul, one_mul]
    calc
      Sinv - V * P * Sinv = (1 + V * P * Sinv) - V * P * Sinv := by nth_rw 1 [hDyson]
      _ = 1 := add_sub_cancel_right 1 _
  have hright : Sinv * (1 - V * P) = 1 := mul_eq_one_comm.mp hleft
  rw [mul_sub, mul_one, ← Matrix.mul_assoc] at hright
  rw [screenedCollectiveInteraction_def]
  exact eq_add_of_sub_eq hright

/-- Polarization expansion $\mathcal{W} - \mathcal{V} = \mathcal{W} \mathcal{P} \mathcal{V}$
for the screened collective four-point interaction. -/
theorem screened_sub_collective_eq {X : Type*} [Fintype X] [DecidableEq X]
    {Sinv V P : FourPointKernel X} (hDyson : Sinv = 1 + V * P * Sinv) :
    screenedCollectiveInteraction Sinv V - V =
      screenedCollectiveInteraction Sinv V * P * V := by
  have hS := invScreening_eq_one_add_screened_mul_pair hDyson
  rw [screenedCollectiveInteraction_def] at hS ⊢
  calc
    Sinv * V - V = (1 + Sinv * V * P) * V - V := by conv_lhs => rw [hS]
    _ = Sinv * V * P * V := by rw [add_mul, one_mul, add_sub_cancel_left]

/-- Inverse Dyson relation $\mathcal{W}^{-1} = \mathcal{V}^{-1} - \mathcal{P}$ whenever
$\mathcal{V}$ is invertible. -/
theorem inv_screened_eq_inv_collective_sub {X : Type*} [Fintype X] [DecidableEq X]
    {Sinv V P : FourPointKernel X} (hDyson : Sinv = 1 + V * P * Sinv) (hV : IsUnit V) :
    (screenedCollectiveInteraction Sinv V)⁻¹ = V⁻¹ - P := by
  have hleft : (1 - V * P) * Sinv = 1 := by
    rw [sub_mul, one_mul]
    calc
      Sinv - V * P * Sinv = (1 + V * P * Sinv) - V * P * Sinv := by nth_rw 1 [hDyson]
      _ = 1 := add_sub_cancel_right 1 _
  have hVinv : V⁻¹ * V = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hV)
  have hprod : (V⁻¹ - P) * screenedCollectiveInteraction Sinv V = 1 := by
    rw [screenedCollectiveInteraction_def]
    calc
      (V⁻¹ - P) * (Sinv * V) = (V⁻¹ * (1 - V * P)) * (Sinv * V) := by
        congr 1; rw [mul_sub, mul_one, ← Matrix.mul_assoc, hVinv, one_mul]
      _ = V⁻¹ * ((1 - V * P) * Sinv) * V := by simp only [Matrix.mul_assoc]
      _ = V⁻¹ * V := by rw [hleft, mul_one]
      _ = 1 := hVinv
  exact Matrix.inv_eq_left_inv hprod

private lemma sum_spin4_x2 {X : Type*} [Fintype X]
    (f : Spin → Spin → Spin → Spin → X → X → ℂ) :
    (∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin, ∑ x₇ : X, ∑ x₈ : X,
        f σ₃ σ₄ σ₅ σ₆ x₇ x₈) =
      ∑ x₇ : X, ∑ x₈ : X, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin,
        f σ₃ σ₄ σ₅ σ₆ x₇ x₈ := by
  have h2 : ∀ σ₃ σ₄ : Spin, (∑ σ₅ : Spin, ∑ σ₆ : Spin, ∑ x₇ : X, ∑ x₈ : X,
      f σ₃ σ₄ σ₅ σ₆ x₇ x₈) =
      ∑ x₇ : X, ∑ x₈ : X, ∑ σ₅ : Spin, ∑ σ₆ : Spin, f σ₃ σ₄ σ₅ σ₆ x₇ x₈ :=
    fun σ₃ σ₄ ↦ sum_spin2_x2 (f σ₃ σ₄)
  simp_rw [h2]
  exact sum_spin2_x2 fun σ₃ σ₄ x₇ x₈ ↦ ∑ σ₅ : Spin, ∑ σ₆ : Spin, f σ₃ σ₄ σ₅ σ₆ x₇ x₈

/-- Hartree-Fock plus $\mathcal{W}$-correlation decomposition of the induced field (`\label{ind}`):
under `IsCrossingSymmetric v` and $\mathcal{S}^{-1} = 1 + \mathcal{W} \mathcal{P}(\mathcal{G})$,
`inducedFieldFromScreening v Sinv G` equals `correlatedInducedField v W G`. -/
theorem inducedFieldFromScreening_eq_correlatedInducedField {X : Type*} [Fintype X] [DecidableEq X]
    {v Sinv W : FourPointKernel X} {G : TwoPointField X}
    (hv : IsCrossingSymmetric v) (hSinv : Sinv = 1 + W * freePairPropagator G) :
    inducedFieldFromScreening v Sinv G = correlatedInducedField v W G := by
  ext ⟨x₁, σ₁⟩ ⟨x₂, σ₂⟩
  rw [inducedFieldFromScreening_apply, correlatedInducedField_apply]
  set S₁ := ∑ x₃ : X, ∑ x₄ : X, ∑ σ₃ : Spin, ∑ σ₄ : Spin,
    v ((x₁, σ₁), (x₂, σ₂)) ((x₃, σ₃), (x₄, σ₄)) * G (x₃, σ₃) (x₄, σ₄)
  set T_W := ∑ x₃ : X, ∑ x₄ : X, ∑ x₅ : X, ∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X,
    ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin, ∑ σ₇ : Spin, ∑ σ₈ : Spin,
      v ((x₁, σ₁), (x₃, σ₃)) ((x₄, σ₄), (x₅, σ₅)) *
        G (x₃, σ₃) (x₆, σ₆) * G (x₇, σ₇) (x₅, σ₅) * G (x₄, σ₄) (x₈, σ₈) *
        W ((x₆, σ₆), (x₂, σ₂)) ((x₇, σ₇), (x₈, σ₈))
  have hS :
      (∑ x₃ : X, ∑ x₄ : X, ∑ x₅ : X, ∑ x₆ : X,
        ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin,
          v ((x₁, σ₁), (x₃, σ₃)) ((x₄, σ₄), (x₅, σ₅)) * G (x₃, σ₃) (x₆, σ₆) *
            Sinv ((x₆, σ₆), (x₂, σ₂)) ((x₅, σ₅), (x₄, σ₄))) =
        -S₁ + T_W := by
    rw [← sum_pair4 fun p₃ p₄ p₅ p₆ ↦
      v ((x₁, σ₁), p₃) (p₄, p₅) * G p₃ p₆ * Sinv (p₆, (x₂, σ₂)) (p₅, p₄)]
    have hsplit : ∀ p₃ p₄ p₅ p₆ : X × Spin,
        v ((x₁, σ₁), p₃) (p₄, p₅) * G p₃ p₆ * Sinv (p₆, (x₂, σ₂)) (p₅, p₄) =
          v ((x₁, σ₁), p₃) (p₄, p₅) * G p₃ p₆ *
            (1 : FourPointKernel X) (p₆, (x₂, σ₂)) (p₅, p₄) +
          v ((x₁, σ₁), p₃) (p₄, p₅) * G p₃ p₆ *
            (W * freePairPropagator G) (p₆, (x₂, σ₂)) (p₅, p₄) := fun _ _ _ _ ↦ by
      rw [hSinv, Matrix.add_apply, mul_add]
    simp only [hsplit, Finset.sum_add_distrib]
    congr 1
    · have hcol :
          (∑ p₃ : X × Spin, ∑ p₄ : X × Spin, ∑ p₅ : X × Spin, ∑ p₆ : X × Spin,
            v ((x₁, σ₁), p₃) (p₄, p₅) * G p₃ p₆ *
              (1 : FourPointKernel X) (p₆, (x₂, σ₂)) (p₅, p₄)) =
            ∑ p₃ : X × Spin, ∑ p₅ : X × Spin,
              v ((x₁, σ₁), p₃) ((x₂, σ₂), p₅) * G p₃ p₅ := by
        refine Finset.sum_congr rfl fun p₃ _ ↦ ?_
        rw [Finset.sum_eq_single (x₂, σ₂)]
        · refine Finset.sum_congr rfl fun p₅ _ ↦ ?_
          rw [Finset.sum_eq_single p₅ (fun p₆ _ hp₆ ↦ by simp [hp₆]) (by simp)]
          simp
        · intro p₄ _ hp₄
          exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hp₄.symm]
        · simp
      rw [hcol, sum_pair2 fun p₃ p₅ ↦ v ((x₁, σ₁), p₃) ((x₂, σ₂), p₅) * G p₃ p₅]
      simp only [S₁, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x₃ _ ↦ Finset.sum_congr rfl fun x₅ _ ↦
        Finset.sum_congr rfl fun σ₃ _ ↦ Finset.sum_congr rfl fun σ₅ _ ↦ ?_
      rw [hv.swap_middle (x₁, σ₁) (x₂, σ₂) (x₃, σ₃) (x₅, σ₅)]
      ring
    · have hexp : ∀ p₃ p₄ p₅ p₆ : X × Spin,
          v ((x₁, σ₁), p₃) (p₄, p₅) * G p₃ p₆ *
              (W * freePairPropagator G) (p₆, (x₂, σ₂)) (p₅, p₄) =
            ∑ p₇ : X × Spin, ∑ p₈ : X × Spin,
              v ((x₁, σ₁), p₃) (p₄, p₅) * G p₃ p₆ * G p₇ p₅ * G p₄ p₈ *
                W (p₆, (x₂, σ₂)) (p₇, p₈) := by
        intro p₃ p₄ p₅ p₆
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₇ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₈ _ ↦ ?_
        rw [freePairPropagator_apply]
        ring
      have hs1 :
          (∑ p₃ : X × Spin, ∑ p₄ : X × Spin, ∑ p₅ : X × Spin, ∑ p₆ : X × Spin,
            v ((x₁, σ₁), p₃) (p₄, p₅) * G p₃ p₆ *
              (W * freePairPropagator G) (p₆, (x₂, σ₂)) (p₅, p₄)) =
            ∑ p₃ : X × Spin, ∑ p₄ : X × Spin, ∑ p₅ : X × Spin, ∑ p₆ : X × Spin,
              ∑ p₇ : X × Spin, ∑ p₈ : X × Spin,
                v ((x₁, σ₁), p₃) (p₄, p₅) * G p₃ p₆ * G p₇ p₅ * G p₄ p₈ *
                  W (p₆, (x₂, σ₂)) (p₇, p₈) :=
        Finset.sum_congr rfl fun p₃ _ ↦ Finset.sum_congr rfl fun p₄ _ ↦
          Finset.sum_congr rfl fun p₅ _ ↦ Finset.sum_congr rfl fun p₆ _ ↦ hexp p₃ p₄ p₅ p₆
      rw [hs1, sum_pair4]
      refine Finset.sum_congr rfl fun x₃ _ ↦ Finset.sum_congr rfl fun x₄ _ ↦
        Finset.sum_congr rfl fun x₅ _ ↦ Finset.sum_congr rfl fun x₆ _ ↦ ?_
      have hs2 : ∀ σ₃ σ₄ σ₅ σ₆ : Spin,
          (∑ p₇ : X × Spin, ∑ p₈ : X × Spin,
            v ((x₁, σ₁), (x₃, σ₃)) ((x₄, σ₄), (x₅, σ₅)) * G (x₃, σ₃) (x₆, σ₆) *
              G p₇ (x₅, σ₅) * G (x₄, σ₄) p₈ * W ((x₆, σ₆), (x₂, σ₂)) (p₇, p₈)) =
            ∑ x₇ : X, ∑ x₈ : X, ∑ σ₇ : Spin, ∑ σ₈ : Spin,
              v ((x₁, σ₁), (x₃, σ₃)) ((x₄, σ₄), (x₅, σ₅)) * G (x₃, σ₃) (x₆, σ₆) *
                G (x₇, σ₇) (x₅, σ₅) * G (x₄, σ₄) (x₈, σ₈) *
                W ((x₆, σ₆), (x₂, σ₂)) ((x₇, σ₇), (x₈, σ₈)) := fun _ _ _ _ ↦
        sum_pair2 _
      refine (Finset.sum_congr rfl fun σ₃ _ ↦ Finset.sum_congr rfl fun σ₄ _ ↦
        Finset.sum_congr rfl fun σ₅ _ ↦ Finset.sum_congr rfl fun σ₆ _ ↦
        hs2 σ₃ σ₄ σ₅ σ₆).trans ?_
      exact sum_spin4_x2 _
  rw [hS]
  ring

private lemma freePairPropagator_mul_inv {X : Type*} [Fintype X] [DecidableEq X]
    {G : TwoPointField X} (hG : IsUnit G) :
    freePairPropagator G * freePairPropagator G⁻¹ = 1 ∧
      freePairPropagator G⁻¹ * freePairPropagator G = 1 := by
  have hGdet := (Matrix.isUnit_iff_isUnit_det _).mp hG
  have hmul : ∀ A B : TwoPointField X, A * B = 1 → B * A = 1 →
      freePairPropagator A * freePairPropagator B = 1 := by
    intro A B hAB hBA
    ext ⟨p₁, p₂⟩ ⟨p₅, p₆⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    simp only [freePairPropagator_apply, Prod.mk.injEq]
    have hsplit :
        (∑ p₃ : X × Spin, ∑ p₄ : X × Spin, A p₁ p₃ * A p₄ p₂ * (B p₃ p₅ * B p₆ p₄)) =
          (∑ p₃ : X × Spin, A p₁ p₃ * B p₃ p₅) * (∑ p₄ : X × Spin, B p₆ p₄ * A p₄ p₂) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h1 : (∑ p₃ : X × Spin, A p₁ p₃ * B p₃ p₅) = if p₁ = p₅ then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hAB p₁) p₅
    have h2 : (∑ p₄ : X × Spin, B p₆ p₄ * A p₄ p₂) = if p₆ = p₂ then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hBA p₆) p₂
    rw [hsplit, h1, h2]
    by_cases hp15 : p₁ = p₅ <;> by_cases hp26 : p₂ = p₆ <;> simp [hp15, hp26, eq_comm]
  exact ⟨hmul G G⁻¹ (Matrix.mul_nonsing_inv _ hGdet) (Matrix.nonsing_inv_mul _ hGdet),
    hmul G⁻¹ G (Matrix.nonsing_inv_mul _ hGdet) (Matrix.mul_nonsing_inv _ hGdet)⟩

/-- Two-particle Green's function expressed via the screened collective four-point interaction
$\mathcal{W}$ (`\label{eqG2}`, `\label{Sinv}`, and `\label{crossW}`):
$G^{(2)}(p_3 p_2, p_5 p_4) = -\mathcal{G}_{p_3, p_2}\mathcal{G}_{p_4, p_5} +
(\mathcal{P}(\mathcal{G}) + \mathcal{P}(\mathcal{G})\mathcal{W}\mathcal{P}(\mathcal{G}))
(p_3 p_2, p_5 p_4)$. -/
def twoParticleGreenOfScreened {X : Type*} [Fintype X]
    (G : TwoPointField X) (W : FourPointKernel X) : FourPointKernel X :=
  Matrix.of fun ⟨p₃, p₂⟩ ⟨p₅, p₄⟩ ↦
    -(G p₃ p₂ * G p₄ p₅) +
      (freePairPropagator G + freePairPropagator G * W * freePairPropagator G)
        (p₃, p₂) (p₅, p₄)

theorem twoParticleGreenOfScreened_def {X : Type*} [Fintype X]
    (G : TwoPointField X) (W : FourPointKernel X) :
    twoParticleGreenOfScreened G W =
      Matrix.of fun ⟨p₃, p₂⟩ ⟨p₅, p₄⟩ ↦
        -(G p₃ p₂ * G p₄ p₅) +
          (freePairPropagator G + freePairPropagator G * W * freePairPropagator G)
            (p₃, p₂) (p₅, p₄) :=
  (rfl)

@[simp]
theorem twoParticleGreenOfScreened_apply {X : Type*} [Fintype X]
    (G : TwoPointField X) (W : FourPointKernel X) (p₃ p₂ p₅ p₄ : X × Spin) :
    twoParticleGreenOfScreened G W (p₃, p₂) (p₅, p₄) =
      -(G p₃ p₂ * G p₄ p₅) +
        (freePairPropagator G + freePairPropagator G * W * freePairPropagator G)
          (p₃, p₂) (p₅, p₄) :=
  (rfl)

private lemma twoParticleGreenOfScreened_pair {X : Type*} [Fintype X]
    (G : TwoPointField X) (W : FourPointKernel X) (a b : (X × Spin) × (X × Spin)) :
    twoParticleGreenOfScreened G W a b =
      -(G a.1 a.2 * G b.2 b.1) +
        (freePairPropagator G + freePairPropagator G * W * freePairPropagator G) a b :=
  (rfl)

private lemma pwp_entry_eq {X : Type*} [Fintype X]
    (G : TwoPointField X) (K : FourPointKernel X) (q₃ q₂ q₅ q₄ : X × Spin) :
    (freePairPropagator G * K * freePairPropagator G) (q₃, q₂) (q₅, q₄) =
      ∑ q : (X × Spin) × (X × Spin) × (X × Spin) × (X × Spin),
        G q₃ q.1 * G q₄ q.2.2.2 * G q.2.1 q₂ * G q.2.2.1 q₅ *
          K (q.1, q.2.1) (q.2.2.1, q.2.2.2) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have h1 : ∀ c d : X × Spin,
      (freePairPropagator G * K) (q₃, q₂) (c, d) * freePairPropagator G (c, d) (q₅, q₄) =
        ∑ a : X × Spin, ∑ b : X × Spin,
          G q₃ a * G q₄ d * G b q₂ * G c q₅ * K (a, b) (c, d) := fun c d ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [freePairPropagator_apply, freePairPropagator_apply]
    ring
  simp_rw [h1]
  have h2 : ∀ c : X × Spin,
      (∑ d, ∑ a, ∑ b, G q₃ a * G q₄ d * G b q₂ * G c q₅ * K (a, b) (c, d)) =
        ∑ a, ∑ b, ∑ d, G q₃ a * G q₄ d * G b q₂ * G c q₅ * K (a, b) (c, d) := fun c ↦ by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  simp_rw [h2]
  rw [Finset.sum_comm]
  have h3 :
      (∑ a, ∑ c, ∑ b, ∑ d, G q₃ a * G q₄ d * G b q₂ * G c q₅ * K (a, b) (c, d)) =
        ∑ a, ∑ b, ∑ c, ∑ d, G q₃ a * G q₄ d * G b q₂ * G c q₅ * K (a, b) (c, d) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [h3]
  symm
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ Fintype.sum_prod_type _

private lemma pwp_swap_middle {X : Type*} [Fintype X]
    (G : TwoPointField X) (W : FourPointKernel X) (p₂ p₃ p₄ p₅ : X × Spin) :
    (freePairPropagator G * W * freePairPropagator G) (p₃, p₅) (p₂, p₄) =
      (freePairPropagator G *
        (Matrix.of fun ⟨a, b⟩ ⟨c, d⟩ ↦ W (a, c) (b, d) : FourPointKernel X) *
        freePairPropagator G) (p₃, p₂) (p₅, p₄) := by
  let e : ((X × Spin) × (X × Spin) × (X × Spin) × (X × Spin)) ≃
      ((X × Spin) × (X × Spin) × (X × Spin) × (X × Spin)) :=
    { toFun := fun ⟨a, b, c, d⟩ ↦ (a, c, b, d)
      invFun := fun ⟨a, b, c, d⟩ ↦ (a, c, b, d)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
  rw [pwp_entry_eq, pwp_entry_eq, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ _ ↦ ?_
  simp only [e, Equiv.coe_fn_mk, Matrix.of_apply]
  ring

private lemma pwp_swap_outer {X : Type*} [Fintype X]
    (G : TwoPointField X) (W : FourPointKernel X) (p₂ p₃ p₄ p₅ : X × Spin) :
    (freePairPropagator G * W * freePairPropagator G) (p₄, p₂) (p₅, p₃) =
      (freePairPropagator G *
        (Matrix.of fun ⟨a, b⟩ ⟨c, d⟩ ↦ W (d, b) (c, a) : FourPointKernel X) *
        freePairPropagator G) (p₃, p₂) (p₅, p₄) := by
  let e : ((X × Spin) × (X × Spin) × (X × Spin) × (X × Spin)) ≃
      ((X × Spin) × (X × Spin) × (X × Spin) × (X × Spin)) :=
    { toFun := fun ⟨a, b, c, d⟩ ↦ (d, b, c, a)
      invFun := fun ⟨a, b, c, d⟩ ↦ (d, b, c, a)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
  rw [pwp_entry_eq, pwp_entry_eq, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ _ ↦ ?_
  simp only [e, Equiv.coe_fn_mk, Matrix.of_apply]
  ring

private lemma antisymm_iff_kernel_eq {X : Type*} [Fintype X] [DecidableEq X]
    {G : TwoPointField X} (hG : IsUnit G) (W W' : FourPointKernel X)
    (idx : (X × Spin) → (X × Spin) → (X × Spin) → (X × Spin) →
      ((X × Spin) × (X × Spin)) × ((X × Spin) × (X × Spin)))
    (hfree : ∀ p₂ p₃ p₄ p₅ : X × Spin,
      let q := idx p₂ p₃ p₄ p₅
      (-(G p₃ p₂ * G p₄ p₅) + freePairPropagator G (p₃, p₂) (p₅, p₄)) =
        -(-(G q.1.1 q.1.2 * G q.2.2 q.2.1) + freePairPropagator G q.1 q.2))
    (hswap : ∀ p₂ p₃ p₄ p₅ : X × Spin,
      let q := idx p₂ p₃ p₄ p₅
      (freePairPropagator G * W * freePairPropagator G) q.1 q.2 =
        (freePairPropagator G * W' * freePairPropagator G) (p₃, p₂) (p₅, p₄)) :
    (∀ p₂ p₃ p₄ p₅ : X × Spin,
      let q := idx p₂ p₃ p₄ p₅
      twoParticleGreenOfScreened G W (p₃, p₂) (p₅, p₄) =
        -twoParticleGreenOfScreened G W q.1 q.2) ↔ W = -W' := by
  let P := freePairPropagator G
  let Pinv := freePairPropagator G⁻¹
  obtain ⟨hPPinv, hPinvP⟩ := freePairPropagator_mul_inv hG
  have hcancel : ∀ K₁ K₂ : FourPointKernel X, P * K₁ * P = P * K₂ * P → K₁ = K₂ := by
    intro K₁ K₂ h
    calc
      K₁ = (Pinv * P) * K₁ * (P * Pinv) := by rw [hPinvP, hPPinv, one_mul, mul_one]
      _ = Pinv * (P * K₁ * P) * Pinv := by simp only [Matrix.mul_assoc]
      _ = Pinv * (P * K₂ * P) * Pinv := by rw [h]
      _ = (Pinv * P) * K₂ * (P * Pinv) := by simp only [Matrix.mul_assoc]
      _ = K₂ := by rw [hPinvP, hPPinv, one_mul, mul_one]
  have heq : (∀ p₂ p₃ p₄ p₅ : X × Spin,
      let q := idx p₂ p₃ p₄ p₅
      twoParticleGreenOfScreened G W (p₃, p₂) (p₅, p₄) =
        -twoParticleGreenOfScreened G W q.1 q.2) ↔ P * W * P = P * (-W') * P := by
    constructor
    · intro h
      ext ⟨p₃, p₂⟩ ⟨p₅, p₄⟩
      have hp := h p₂ p₃ p₄ p₅
      simp only [twoParticleGreenOfScreened_pair, Matrix.add_apply] at hp
      have hs := hswap p₂ p₃ p₄ p₅
      have hf := hfree p₂ p₃ p₄ p₅
      have hneg : (P * (-W') * P) (p₃, p₂) (p₅, p₄) = -((P * W' * P) (p₃, p₂) (p₅, p₄)) := by
        rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply]
      rw [hneg]
      linear_combination hp - hf - hs
    · intro h p₂ p₃ p₄ p₅
      have hp := congrFun (congrFun h (p₃, p₂)) (p₅, p₄)
      have hneg : (P * (-W') * P) (p₃, p₂) (p₅, p₄) = -((P * W' * P) (p₃, p₂) (p₅, p₄)) := by
        rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply]
      have hs := hswap p₂ p₃ p₄ p₅
      have hf := hfree p₂ p₃ p₄ p₅
      simp only [twoParticleGreenOfScreened_pair, Matrix.add_apply]
      linear_combination hp + hneg + hs + hf
  rw [heq]
  exact ⟨hcancel W (-W'), fun h ↦ by rw [h]⟩

/-- Crossing symmetry `\label{crossW}` of the screened collective four-point interaction
$\mathcal{W}$ is equivalent to fermionic antisymmetry of the two-particle Green's function
`twoParticleGreenOfScreened G W` under exchanges $p_2 \leftrightarrow p_5$ and $p_3 \leftrightarrow
p_4$ whenever $\mathcal{G}$ is invertible. -/
theorem isCrossingSymmetric_iff_twoParticleGreen_antisymm {X : Type*} [Fintype X] [DecidableEq X]
    {G : TwoPointField X} (hG : IsUnit G) (W : FourPointKernel X) :
    IsCrossingSymmetric W ↔
      (∀ p₂ p₃ p₄ p₅ : X × Spin,
        twoParticleGreenOfScreened G W (p₃, p₂) (p₅, p₄) =
          -twoParticleGreenOfScreened G W (p₃, p₅) (p₂, p₄)) ∧
      (∀ p₂ p₃ p₄ p₅ : X × Spin,
        twoParticleGreenOfScreened G W (p₃, p₂) (p₅, p₄) =
          -twoParticleGreenOfScreened G W (p₄, p₂) (p₅, p₃)) := by
  let Wm : FourPointKernel X := Matrix.of fun ⟨a, b⟩ ⟨c, d⟩ ↦ W (a, c) (b, d)
  let Wo : FourPointKernel X := Matrix.of fun ⟨a, b⟩ ⟨c, d⟩ ↦ W (d, b) (c, a)
  have hm_iff := antisymm_iff_kernel_eq hG W Wm (fun p₂ p₃ p₄ p₅ ↦ ((p₃, p₅), (p₂, p₄)))
    (fun p₂ p₃ p₄ p₅ ↦ by simp only [freePairPropagator_apply]; ring)
    (fun p₂ p₃ p₄ p₅ ↦ pwp_swap_middle G W p₂ p₃ p₄ p₅)
  have ho_iff := antisymm_iff_kernel_eq hG W Wo (fun p₂ p₃ p₄ p₅ ↦ ((p₄, p₂), (p₅, p₃)))
    (fun p₂ p₃ p₄ p₅ ↦ by simp only [freePairPropagator_apply]; ring)
    (fun p₂ p₃ p₄ p₅ ↦ pwp_swap_outer G W p₂ p₃ p₄ p₅)
  rw [isCrossingSymmetric_def, hm_iff, ho_iff]
  constructor
  · rintro ⟨hm, ho⟩
    exact ⟨by ext ⟨a, b⟩ ⟨c, d⟩; simpa [Wm] using hm a b c d,
      by ext ⟨a, b⟩ ⟨c, d⟩; simpa [Wo] using ho a b c d⟩
  · rintro ⟨hm, ho⟩
    exact ⟨fun a b c d ↦ by simpa [Wm] using congrFun (congrFun hm (a, b)) (c, d),
      fun a b c d ↦ by simpa [Wo] using congrFun (congrFun ho (a, b)) (c, d)⟩

/-! ### 3. Spin Susceptibility, Spin-Sector Conservation, and Bethe-Salpeter (Sec. II.F) -/

/-- Interacting four-point electron-hole propagator
$\mathcal{R}^{\sigma_1 \sigma_2}_{\sigma_3 \sigma_4}(12, 34) =
\delta \varrho_{\sigma_2 \sigma_1}(2^+ 1) / \delta \varphi^{\mathrm{ext}}_{\sigma_3 \sigma_4}
(3^+ 4)$ (`\label{firstR}`). -/
noncomputable def interactingSusceptibility {X : Type*} [Finite X] [DecidableEq X]
    (rhoOfExt : TwoPointField X → TwoPointField X) (φext : TwoPointField X) :
    FourPointKernel X :=
  let _ : Fintype X := Fintype.ofFinite X
  Matrix.of fun ⟨p₁, p₂⟩ ⟨p₃, p₄⟩ ↦
    fderiv ℂ rhoOfExt φext (Matrix.single p₃ p₄ 1) p₂ p₁

theorem interactingSusceptibility_def {X : Type*} [Finite X] [DecidableEq X]
    (rhoOfExt : TwoPointField X → TwoPointField X) (φext : TwoPointField X) :
    interactingSusceptibility rhoOfExt φext =
      Matrix.of fun ⟨p₁, p₂⟩ ⟨p₃, p₄⟩ ↦
        fderiv ℂ rhoOfExt φext (Matrix.single p₃ p₄ 1) p₂ p₁ :=
  (rfl)

@[simp]
theorem interactingSusceptibility_apply {X : Type*} [Finite X] [DecidableEq X]
    (rhoOfExt : TwoPointField X → TwoPointField X) (φext : TwoPointField X)
    (p₁ p₂ p₃ p₄ : X × Spin) :
    interactingSusceptibility rhoOfExt φext (p₁, p₂) (p₃, p₄) =
      fderiv ℂ rhoOfExt φext (Matrix.single p₃ p₄ 1) p₂ p₁ :=
  (rfl)

/-- Factorization $\mathcal{R} = \mathcal{P} \mathcal{S}^{-1}$ of the interacting electron-hole
propagator into the free pair propagator $\mathcal{P}$ and the inverse screening tensor
$\mathcal{S}^{-1}$ (Sec. II.F). -/
theorem interactingSusceptibility_eq_free_mul_invScreening
    {X : Type*} [Fintype X] [DecidableEq X]
    (G₀inv : TwoPointField X) {φtot : TwoPointField X → TwoPointField X} {φext : TwoPointField X}
    (hdiff : DifferentiableAt ℂ φtot φext) (hU : IsUnit (G₀inv - φtot φext)) :
    interactingSusceptibility
        (fun ψ ↦ spinDensityOfGreen (greenOfTotalField G₀inv (φtot ψ))) φext =
      freePairPropagator (greenOfTotalField G₀inv (φtot φext)) * jacobianFourPoint φtot φext := by
  have hGdiff := (fderiv_greenOfTotalField G₀inv hU 0).1
  have hcomp : DifferentiableAt ℂ (fun ψ ↦ greenOfTotalField G₀inv (φtot ψ)) φext :=
    hGdiff.comp φext hdiff
  ext ⟨p₁, p₂⟩ ⟨p₃, p₄⟩
  rw [interactingSusceptibility_apply,
    ← jacobianFourPoint_apply (fun ψ ↦ spinDensityOfGreen (greenOfTotalField G₀inv (φtot ψ)))
      φext p₂ p₁ p₃ p₄,
    jacobianFourPoint_spinDensity_comp hcomp]
  change jacobianFourPoint (greenOfTotalField G₀inv ∘ φtot) φext (p₁, p₂) (p₃, p₄) = _
  rw [jacobianFourPoint_comp hGdiff hdiff, jacobianFourPoint_greenOfTotalField G₀inv hU]

/-- Two-point physical contraction $K^{\sigma_1 \sigma_2}_{\sigma_3 \sigma_4}(13) =
K^{\sigma_1 \sigma_2}_{\sigma_3 \sigma_4}(11, 33)$ of a four-point spacetime-spin kernel
(`\label{susc}`). -/
def contractFourPoint {X : Type*} (K : FourPointKernel X) :
    Matrix (X × Spin × Spin) (X × Spin × Spin) ℂ :=
  Matrix.of fun ⟨x₁, σ₁, σ₂⟩ ⟨x₃, σ₃, σ₄⟩ ↦ K ((x₁, σ₁), (x₁, σ₂)) ((x₃, σ₃), (x₃, σ₄))

theorem contractFourPoint_def {X : Type*} (K : FourPointKernel X) :
    contractFourPoint K =
      Matrix.of fun ⟨x₁, σ₁, σ₂⟩ ⟨x₃, σ₃, σ₄⟩ ↦ K ((x₁, σ₁), (x₁, σ₂)) ((x₃, σ₃), (x₃, σ₄)) :=
  (rfl)

@[simp]
theorem contractFourPoint_apply {X : Type*} (K : FourPointKernel X)
    (x₁ x₃ : X) (σ₁ σ₂ σ₃ σ₄ : Spin) :
    contractFourPoint K (x₁, σ₁, σ₂) (x₃, σ₃, σ₄) =
      K ((x₁, σ₁), (x₁, σ₂)) ((x₃, σ₃), (x₃, σ₄)) :=
  (rfl)

/-- Pauli four-vector representation of the physical susceptibility (`\label{sjsj}`):
$\mathcal{R}^{\sigma_1 \sigma_2}_{\sigma_3 \sigma_4}(13) = \frac{1}{4} \sum_{\mu, \nu}
\sigma^\mu_{\sigma_1 \sigma_2} (\delta \varrho_\mu(11) / \delta \varphi^{\mathrm{ext}}_\nu(33))
\sigma^\nu_{\sigma_4 \sigma_3}$. -/
theorem contract_interactingSusceptibility_eq_pauli
    {X : Type*} [Finite X] [DecidableEq X]
    {rhoOfExt : TwoPointField X → TwoPointField X} {φext : TwoPointField X}
    (hdiff : DifferentiableAt ℂ rhoOfExt φext)
    (x₁ x₃ : X) (σ₁ σ₂ σ₃ σ₄ : Spin) :
    contractFourPoint (interactingSusceptibility rhoOfExt φext)
        (x₁, σ₁, σ₂) (x₃, σ₃, σ₄) =
      ∑ μ : PauliIndex, ∑ ν : PauliIndex,
        ((2 : ℂ)⁻¹ * pauliFour μ σ₁ σ₂) *
          fderiv ℂ (fun φ₄ ↦ densityFourVecEquiv.symm (rhoOfExt (fieldFourVecEquiv φ₄)))
            (fieldFourVecEquiv.symm φext) (fourVecBasis x₃ x₃ ν) x₁ x₁ μ *
          ((2 : ℂ)⁻¹ * pauliFour ν σ₄ σ₃) := by
  let _ : Fintype X := Fintype.ofFinite X
  let F₄ : FourVecField X → FourVecField X :=
    fun φ₄ ↦ densityFourVecEquiv.symm (rhoOfExt (fieldFourVecEquiv φ₄))
  let Ldens := LinearMap.toContinuousLinearMap (densityFourVecEquiv (X := X)).symm.toLinearMap
  let Linv := LinearMap.toContinuousLinearMap (densityFourVecEquiv (X := X)).toLinearMap
  let Lf := LinearMap.toContinuousLinearMap (fieldFourVecEquiv (X := X)).toLinearMap
  have hF₄ : DifferentiableAt ℂ F₄ (fieldFourVecEquiv.symm φext) := by
    have hd : DifferentiableAt ℂ rhoOfExt (Lf (fieldFourVecEquiv.symm φext)) := by
      change DifferentiableAt ℂ rhoOfExt (fieldFourVecEquiv (fieldFourVecEquiv.symm φext))
      simpa using hdiff
    exact Ldens.differentiableAt.comp _ (hd.comp _ Lf.differentiableAt)
  have hderiv_rho :
      fderiv ℂ rhoOfExt φext (Matrix.single (x₃, σ₃) (x₃, σ₄) 1) =
        Linv (fderiv ℂ (fun N ↦ F₄ (fieldFourVecEquiv.symm N)) φext
          (Matrix.single (x₃, σ₃) (x₃, σ₄) 1)) := by
    have hsub : DifferentiableAt ℂ (fun N ↦ F₄ (fieldFourVecEquiv.symm N)) φext := by
      have hF₄_comp : (fun N ↦ F₄ (fieldFourVecEquiv.symm N)) = fun N ↦ Ldens (rhoOfExt N) := by
        ext N a b μ; simp [F₄, Ldens]
      rw [hF₄_comp]; exact Ldens.differentiableAt.comp φext hdiff
    have hc : fderiv ℂ (fun N ↦ Linv (F₄ (fieldFourVecEquiv.symm N))) φext =
        Linv.comp (fderiv ℂ (fun N ↦ F₄ (fieldFourVecEquiv.symm N)) φext) :=
      (Linv.hasFDerivAt.comp φext hsub.hasFDerivAt).fderiv
    have hfun : rhoOfExt = fun N ↦ Linv (F₄ (fieldFourVecEquiv.symm N)) := by
      ext N p q
      change rhoOfExt N p q = densityFourVecEquiv
        (densityFourVecEquiv.symm (rhoOfExt (fieldFourVecEquiv (fieldFourVecEquiv.symm N)))) p q
      simp
    conv_lhs => rw [hfun, hc]
    rfl
  rw [contractFourPoint_apply, interactingSusceptibility_apply, hderiv_rho,
    fderiv_comp_fieldFourVecEquiv_symm hF₄ x₃ x₃ σ₃ σ₄]
  change densityFourVecEquiv
      (∑ ν : PauliIndex, ((2 : ℂ)⁻¹ * pauliFour ν σ₄ σ₃) •
        fderiv ℂ F₄ (fieldFourVecEquiv.symm φext) (fourVecBasis x₃ x₃ ν))
      (x₁, σ₂) (x₁, σ₁) = _
  rw [map_sum]
  simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, densityFourVecEquiv_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring

/-- Four-point Bethe-Salpeter equation $\mathcal{R} = \mathcal{P} + \mathcal{P} \mathcal{V}
\mathcal{R}$ for the interacting electron-hole propagator (`\label{eqgreat}` before spin-sector
projection). -/
theorem interactingSusceptibility_bse {X : Type*} [Fintype X] [DecidableEq X]
    (G₀inv : TwoPointField X) (φindOfRho φtot : TwoPointField X → TwoPointField X)
    (φext : TwoPointField X)
    (hfields : ∀ ψ, φtot ψ =
      totalField ψ (φindOfRho (spinDensityOfGreen (greenOfTotalField G₀inv (φtot ψ)))))
    (hφtot : DifferentiableAt ℂ φtot φext)
    (hφind : DifferentiableAt ℂ φindOfRho
      (spinDensityOfGreen (greenOfTotalField G₀inv (φtot φext))))
    (hU : IsUnit (G₀inv - φtot φext)) :
    let G := greenOfTotalField G₀inv (φtot φext)
    let R := interactingSusceptibility
      (fun ψ ↦ spinDensityOfGreen (greenOfTotalField G₀inv (φtot ψ))) φext
    let P := freePairPropagator G
    let V := collectiveFourPointVertex φindOfRho (spinDensityOfGreen G)
    R = P + P * V * R := by
  intro G R P V
  have hR := interactingSusceptibility_eq_free_mul_invScreening G₀inv hφtot hU
  have hS := jacobianFourPoint_totalField_dyson G₀inv φindOfRho φtot φext hfields hφtot hφind hU
  calc
    R = P * jacobianFourPoint φtot φext := hR
    _ = P * (1 + V * P * jacobianFourPoint φtot φext) := by conv_lhs => rw [hS]
    _ = P + P * V * (P * jacobianFourPoint φtot φext) := by noncomm_ring
    _ = P + P * V * R := by rw [← hR]

/-- Spin-sector conservation predicate on `FourPointKernel X`: matrix elements vanish between
distinct total spin-flip sectors $\{(\uparrow, \uparrow), (\downarrow, \downarrow)\}$,
$\{(\uparrow, \downarrow)\}$, and $\{(\downarrow, \uparrow)\}$. -/
def IsSpinConservingFourPoint {X : Type*} (M : FourPointKernel X) : Prop :=
  ∀ x₁ x₂ x₃ x₄ : X, ∀ σ : Spin,
    M ((x₁, spinDown), (x₂, spinUp)) ((x₃, σ), (x₄, σ)) = 0 ∧
    M ((x₁, spinDown), (x₂, spinUp)) ((x₃, spinUp), (x₄, spinDown)) = 0 ∧
    M ((x₁, spinUp), (x₂, spinDown)) ((x₃, σ), (x₄, σ)) = 0 ∧
    M ((x₁, spinUp), (x₂, spinDown)) ((x₃, spinDown), (x₄, spinUp)) = 0 ∧
    M ((x₁, σ), (x₂, σ)) ((x₃, spinDown), (x₄, spinUp)) = 0 ∧
    M ((x₁, σ), (x₂, σ)) ((x₃, spinUp), (x₄, spinDown)) = 0

theorem isSpinConservingFourPoint_def {X : Type*} (M : FourPointKernel X) :
    IsSpinConservingFourPoint M ↔
      ∀ x₁ x₂ x₃ x₄ : X, ∀ σ : Spin,
        M ((x₁, spinDown), (x₂, spinUp)) ((x₃, σ), (x₄, σ)) = 0 ∧
        M ((x₁, spinDown), (x₂, spinUp)) ((x₃, spinUp), (x₄, spinDown)) = 0 ∧
        M ((x₁, spinUp), (x₂, spinDown)) ((x₃, σ), (x₄, σ)) = 0 ∧
        M ((x₁, spinUp), (x₂, spinDown)) ((x₃, spinDown), (x₄, spinUp)) = 0 ∧
        M ((x₁, σ), (x₂, σ)) ((x₃, spinDown), (x₄, spinUp)) = 0 ∧
        M ((x₁, σ), (x₂, σ)) ((x₃, spinUp), (x₄, spinDown)) = 0 :=
  Iff.rfl

private def spinSectorWeight4 : Spin → Spin → ℂ
  | 0, 0 => 1
  | 1, 1 => 1
  | 0, 1 => 2
  | 1, 0 => 3

private lemma spin_eq_up_or_down (σ : Spin) : σ = spinUp ∨ σ = spinDown := by
  fin_cases σ
  · exact Or.inl spinUp_def.symm
  · exact Or.inr spinDown_def.symm

private lemma isSpinConservingFourPoint_iff_comm_diag {X : Type*} [Fintype X] [DecidableEq X]
    (M : FourPointKernel X) :
    IsSpinConservingFourPoint M ↔
      Matrix.diagonal (fun p : (X × Spin) × (X × Spin) ↦ spinSectorWeight4 p.1.2 p.2.2) * M =
        M * Matrix.diagonal
          (fun p : (X × Spin) × (X × Spin) ↦ spinSectorWeight4 p.1.2 p.2.2) := by
  constructor
  · intro hM
    ext ⟨⟨x₁, σ₁⟩, ⟨x₂, σ₂⟩⟩ ⟨⟨x₃, σ₃⟩, ⟨x₄, σ₄⟩⟩
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    have h00_01 := (hM x₁ x₂ x₃ x₄ spinUp).2.2.2.2.2
    have h00_10 := (hM x₁ x₂ x₃ x₄ spinUp).2.2.2.2.1
    have h01_00 := (hM x₁ x₂ x₃ x₄ spinUp).2.2.1
    have h01_10 := (hM x₁ x₂ x₃ x₄ spinUp).2.2.2.1
    have h01_11 := (hM x₁ x₂ x₃ x₄ spinDown).2.2.1
    have h10_00 := (hM x₁ x₂ x₃ x₄ spinUp).1
    have h10_01 := (hM x₁ x₂ x₃ x₄ spinUp).2.1
    have h10_11 := (hM x₁ x₂ x₃ x₄ spinDown).1
    have h11_01 := (hM x₁ x₂ x₃ x₄ spinDown).2.2.2.2.2
    have h11_10 := (hM x₁ x₂ x₃ x₄ spinDown).2.2.2.2.1
    by_cases hw : spinSectorWeight4 σ₁ σ₂ = spinSectorWeight4 σ₃ σ₄
    · rw [hw, mul_comm]
    · have h0 : M ((x₁, σ₁), (x₂, σ₂)) ((x₃, σ₃), (x₄, σ₄)) = 0 := by
        rcases spin_eq_up_or_down σ₁ with rfl | rfl <;>
          rcases spin_eq_up_or_down σ₂ with rfl | rfl <;>
          rcases spin_eq_up_or_down σ₃ with rfl | rfl <;>
          rcases spin_eq_up_or_down σ₄ with rfl | rfl <;>
          first
            | (exfalso; apply hw; norm_num [spinSectorWeight4, spinUp_def, spinDown_def]; done)
            | exact h00_01 | exact h00_10 | exact h01_00 | exact h01_10 | exact h01_11
            | exact h10_00 | exact h10_01 | exact h10_11 | exact h11_01 | exact h11_10
      rw [h0, mul_zero, zero_mul]
  · intro hcomm x₁ x₂ x₃ x₄ σ
    have hzero : ∀ {σ₁ σ₂ σ₃ σ₄ : Spin},
        spinSectorWeight4 σ₁ σ₂ ≠ spinSectorWeight4 σ₃ σ₄ →
          M ((x₁, σ₁), (x₂, σ₂)) ((x₃, σ₃), (x₄, σ₄)) = 0 := by
      intro σ₁ σ₂ σ₃ σ₄ hne
      have h0 := congrFun (congrFun hcomm ((x₁, σ₁), (x₂, σ₂))) ((x₃, σ₃), (x₄, σ₄))
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h0
      have hfac : (spinSectorWeight4 σ₁ σ₂ - spinSectorWeight4 σ₃ σ₄) *
          M ((x₁, σ₁), (x₂, σ₂)) ((x₃, σ₃), (x₄, σ₄)) = 0 := by
        linear_combination h0
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
    rcases spin_eq_up_or_down σ with rfl | rfl <;>
      refine ⟨hzero ?_, hzero ?_, hzero ?_, hzero ?_, hzero ?_, hzero ?_⟩ <;>
      norm_num [spinUp_def, spinDown_def, spinSectorWeight4]

@[simp]
theorem isSpinConservingFourPoint_zero {X : Type*} :
    IsSpinConservingFourPoint (0 : FourPointKernel X) :=
  fun _ _ _ _ _ ↦ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

@[simp]
theorem isSpinConservingFourPoint_one {X : Type*} [DecidableEq X] :
    IsSpinConservingFourPoint (1 : FourPointKernel X) := by
  intro x₁ x₂ x₃ x₄ σ
  rcases spin_eq_up_or_down σ with rfl | rfl <;> simp [spinDown_ne_spinUp, spinUp_ne_spinDown]

theorem isSpinConservingFourPoint_add {X : Type*} {A B : FourPointKernel X}
    (hA : IsSpinConservingFourPoint A) (hB : IsSpinConservingFourPoint B) :
    IsSpinConservingFourPoint (A + B) := by
  intro x₁ x₂ x₃ x₄ σ
  rcases hA x₁ x₂ x₃ x₄ σ with ⟨a1, a2, a3, a4, a5, a6⟩
  rcases hB x₁ x₂ x₃ x₄ σ with ⟨b1, b2, b3, b4, b5, b6⟩
  simp [Matrix.add_apply, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6]

theorem isSpinConservingFourPoint_sub {X : Type*} {A B : FourPointKernel X}
    (hA : IsSpinConservingFourPoint A) (hB : IsSpinConservingFourPoint B) :
    IsSpinConservingFourPoint (A - B) := by
  intro x₁ x₂ x₃ x₄ σ
  rcases hA x₁ x₂ x₃ x₄ σ with ⟨a1, a2, a3, a4, a5, a6⟩
  rcases hB x₁ x₂ x₃ x₄ σ with ⟨b1, b2, b3, b4, b5, b6⟩
  simp [Matrix.sub_apply, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6]

theorem isSpinConservingFourPoint_smul {X : Type*} (c : ℂ) {A : FourPointKernel X}
    (hA : IsSpinConservingFourPoint A) :
    IsSpinConservingFourPoint (c • A) := by
  intro x₁ x₂ x₃ x₄ σ
  rcases hA x₁ x₂ x₃ x₄ σ with ⟨a1, a2, a3, a4, a5, a6⟩
  simp [Matrix.smul_apply, a1, a2, a3, a4, a5, a6]

/-- For a spin-diagonal Green's function $\mathcal{G}$, the free pair propagator
$\mathcal{P}(\mathcal{G})$ conserves the total spin sector (Sec. II.F). -/
theorem isSpinConservingFourPoint_freePairPropagator {X : Type*} {G : TwoPointField X}
    (hG : IsSpinDiagonal G) :
    IsSpinConservingFourPoint (freePairPropagator G) := by
  rw [isSpinConservingFourPoint_def]
  have hG' := (isSpinDiagonal_def G).mp hG
  intro x₁ x₂ x₃ x₄ σ
  have hdu13 := hG' x₁ x₃ spinDown spinUp spinDown_ne_spinUp
  have hud13 := hG' x₁ x₃ spinUp spinDown spinUp_ne_spinDown
  have hdu42 := hG' x₄ x₂ spinDown spinUp spinDown_ne_spinUp
  have hud42 := hG' x₄ x₂ spinUp spinDown spinUp_ne_spinDown
  rcases spin_eq_up_or_down σ with rfl | rfl <;>
    simp [freePairPropagator_apply, hdu13, hud13, hdu42, hud42]

/-- The bare crossing-symmetric interaction kernel `bareCrossingKernel v` conserves the total
spin sector unconditionally. -/
theorem isSpinConservingFourPoint_bareCrossingKernel {I : Type*} (v : I → I → I → I → ℂ) :
    IsSpinConservingFourPoint (bareCrossingKernel v) := by
  rw [isSpinConservingFourPoint_def]
  intro x₁ x₂ x₃ x₄ σ
  rcases spin_eq_up_or_down σ with rfl | rfl <;>
    simp [bareCrossingKernel_apply, crossingInteraction_eq, spinDown_ne_spinUp, spinUp_ne_spinDown]

/-- Product of two spin-sector-conserving four-point kernels conserves the total spin sector. -/
theorem isSpinConservingFourPoint_mul {X : Type*} [Fintype X]
    {A B : FourPointKernel X} (hA : IsSpinConservingFourPoint A)
    (hB : IsSpinConservingFourPoint B) :
    IsSpinConservingFourPoint (A * B) := by
  classical
  rw [isSpinConservingFourPoint_iff_comm_diag] at hA hB ⊢
  calc
    _ * (A * B) = (_ * A) * B := (Matrix.mul_assoc _ A B).symm
    _ = (A * _) * B := by rw [hA]
    _ = A * (_ * B) := Matrix.mul_assoc A _ B
    _ = A * (B * _) := by rw [hB]
    _ = (A * B) * _ := (Matrix.mul_assoc A B _).symm

/-- Inverse of an invertible spin-sector-conserving four-point kernel conserves the total spin
sector, proved by commuting with the diagonal spin-sector weight matrix. -/
theorem isSpinConservingFourPoint_inv {X : Type*} [Fintype X] [DecidableEq X]
    {M : FourPointKernel X} (hU : IsUnit M) (hM : IsSpinConservingFourPoint M) :
    IsSpinConservingFourPoint M⁻¹ := by
  let u : (FourPointKernel X)ˣ := hU.unit
  have hu_val : (u : FourPointKernel X) = M := IsUnit.unit_spec hU
  have hu_inv : M⁻¹ = (↑u⁻¹ : FourPointKernel X) := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu_val, Ring.inverse_unit]
  rw [isSpinConservingFourPoint_iff_comm_diag] at hM ⊢
  let D : FourPointKernel X :=
    Matrix.diagonal fun p : (X × Spin) × (X × Spin) ↦ spinSectorWeight4 p.1.2 p.2.2
  change D * M⁻¹ = M⁻¹ * D
  change D * M = M * D at hM
  rw [hu_inv]
  rw [← hu_val] at hM
  calc
    D * (↑u⁻¹ : FourPointKernel X)
      = (↑u⁻¹ : FourPointKernel X) * (u : FourPointKernel X) * D * (↑u⁻¹ : FourPointKernel X) := by
        rw [Units.inv_mul, one_mul]
    _ = (↑u⁻¹ : FourPointKernel X) * ((u : FourPointKernel X) * D) *
          (↑u⁻¹ : FourPointKernel X) := by simp only [Matrix.mul_assoc]
    _ = (↑u⁻¹ : FourPointKernel X) * (D * (u : FourPointKernel X)) *
          (↑u⁻¹ : FourPointKernel X) := by rw [hM]
    _ = (↑u⁻¹ : FourPointKernel X) * D *
          ((u : FourPointKernel X) * (↑u⁻¹ : FourPointKernel X)) := by simp only [Matrix.mul_assoc]
    _ = (↑u⁻¹ : FourPointKernel X) * D := by rw [Units.mul_inv, mul_one]

private lemma sum_spinPair_down_up {X : Type*} [Fintype X]
    (f : (X × Spin) × (X × Spin) → ℂ)
    (hf : ∀ x₅ x₆ : X, ∀ σ₅ σ₆ : Spin, (σ₅, σ₆) ≠ (spinDown, spinUp) →
      f ((x₅, σ₅), (x₆, σ₆)) = 0) :
    (∑ p : (X × Spin) × (X × Spin), f p) =
      ∑ x₅ : X, ∑ x₆ : X, f ((x₅, spinDown), (x₆, spinUp)) := by
  rw [Fintype.sum_prod_type, sum_pair2 fun p₁ p₂ ↦ f (p₁, p₂)]
  refine Finset.sum_congr rfl fun x₅ _ ↦ Finset.sum_congr rfl fun x₆ _ ↦ ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have h00 : ((0 : Spin), (0 : Spin)) ≠ (spinDown, spinUp) := by simp [spinDown_def, spinUp_def]
  have h01 : ((0 : Spin), (1 : Spin)) ≠ (spinDown, spinUp) := by simp [spinDown_def, spinUp_def]
  have h11 : ((1 : Spin), (1 : Spin)) ≠ (spinDown, spinUp) := by simp [spinDown_def, spinUp_def]
  rw [hf x₅ x₆ 0 0 h00, hf x₅ x₆ 0 1 h01, hf x₅ x₆ 1 1 h11, spinDown_def, spinUp_def]
  ring

/-- Block projection of the Bethe-Salpeter equation $\mathcal{R} = \mathcal{P} +
\mathcal{P} \mathcal{V} \mathcal{R}$ onto the $(\downarrow\uparrow, \downarrow\uparrow)$
spin-flip sector (`\label{eqgreat}`): when $\mathcal{P}$ and $\mathcal{R}$ conserve spin sectors,
the intermediate sums decouple from the equal-spin and $(\uparrow\downarrow)$ blocks. -/
theorem betheSalpeter_spinFlip_sector {X : Type*} [Fintype X]
    {R P V : FourPointKernel X}
    (hP : IsSpinConservingFourPoint P) (hR : IsSpinConservingFourPoint R)
    (hBSE : R = P + P * V * R) (x₁ x₂ x₃ x₄ : X) :
    R ((x₁, spinDown), (x₂, spinUp)) ((x₃, spinDown), (x₄, spinUp)) =
      P ((x₁, spinDown), (x₂, spinUp)) ((x₃, spinDown), (x₄, spinUp)) +
        ∑ x₅ : X, ∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X,
          P ((x₁, spinDown), (x₂, spinUp)) ((x₅, spinDown), (x₆, spinUp)) *
            V ((x₅, spinDown), (x₆, spinUp)) ((x₇, spinDown), (x₈, spinUp)) *
            R ((x₇, spinDown), (x₈, spinUp)) ((x₃, spinDown), (x₄, spinUp)) := by
  have h1 := congrFun (congrFun hBSE ((x₁, spinDown), (x₂, spinUp))) ((x₃, spinDown), (x₄, spinUp))
  rw [Matrix.add_apply, Matrix.mul_apply] at h1
  refine h1.trans ?_
  congr 1
  have hP0 : ∀ x₅ x₆ : X, ∀ σ₅ σ₆ : Spin, (σ₅, σ₆) ≠ (spinDown, spinUp) →
      P ((x₁, spinDown), (x₂, spinUp)) ((x₅, σ₅), (x₆, σ₆)) = 0 := by
    intro x₅ x₆ σ₅ σ₆ hne
    rcases spin_eq_up_or_down σ₅ with rfl | rfl <;> rcases spin_eq_up_or_down σ₆ with rfl | rfl
    · exact (hP x₁ x₂ x₅ x₆ spinUp).1
    · exact (hP x₁ x₂ x₅ x₆ spinUp).2.1
    · exact False.elim (hne rfl)
    · exact (hP x₁ x₂ x₅ x₆ spinDown).1
  have hR0 : ∀ x₇ x₈ : X, ∀ σ₇ σ₈ : Spin, (σ₇, σ₈) ≠ (spinDown, spinUp) →
      R ((x₇, σ₇), (x₈, σ₈)) ((x₃, spinDown), (x₄, spinUp)) = 0 := by
    intro x₇ x₈ σ₇ σ₈ hne
    rcases spin_eq_up_or_down σ₇ with rfl | rfl <;> rcases spin_eq_up_or_down σ₈ with rfl | rfl
    · exact (hR x₇ x₈ x₃ x₄ spinUp).2.2.2.2.1
    · exact (hR x₇ x₈ x₃ x₄ spinUp).2.2.2.1
    · exact False.elim (hne rfl)
    · exact (hR x₇ x₈ x₃ x₄ spinDown).2.2.2.2.1
  rw [sum_spinPair_down_up
    (fun p ↦ (P * V) ((x₁, spinDown), (x₂, spinUp)) p * R p ((x₃, spinDown), (x₄, spinUp)))
    fun x₇ x₈ σ₇ σ₈ hne ↦ by rw [hR0 x₇ x₈ σ₇ σ₈ hne, mul_zero]]
  have hPV : ∀ x₇ x₈ : X,
      (P * V) ((x₁, spinDown), (x₂, spinUp)) ((x₇, spinDown), (x₈, spinUp)) =
        ∑ x₅ : X, ∑ x₆ : X,
          P ((x₁, spinDown), (x₂, spinUp)) ((x₅, spinDown), (x₆, spinUp)) *
            V ((x₅, spinDown), (x₆, spinUp)) ((x₇, spinDown), (x₈, spinUp)) := fun x₇ x₈ ↦ by
    rw [Matrix.mul_apply]
    exact sum_spinPair_down_up
      (fun p ↦ P ((x₁, spinDown), (x₂, spinUp)) p * V p ((x₇, spinDown), (x₈, spinUp)))
      fun x₅ x₆ σ₅ σ₆ hne ↦ by rw [hP0 x₅ x₆ σ₅ σ₆ hne, zero_mul]
  simp_rw [hPV, Finset.sum_mul]
  have hL : ∀ x₇ : X,
      (∑ x₈ : X, ∑ x₅ : X, ∑ x₆ : X,
        P ((x₁, spinDown), (x₂, spinUp)) ((x₅, spinDown), (x₆, spinUp)) *
          V ((x₅, spinDown), (x₆, spinUp)) ((x₇, spinDown), (x₈, spinUp)) *
          R ((x₇, spinDown), (x₈, spinUp)) ((x₃, spinDown), (x₄, spinUp))) =
        ∑ x₅ : X, ∑ x₆ : X, ∑ x₈ : X,
          P ((x₁, spinDown), (x₂, spinUp)) ((x₅, spinDown), (x₆, spinUp)) *
            V ((x₅, spinDown), (x₆, spinUp)) ((x₇, spinDown), (x₈, spinUp)) *
            R ((x₇, spinDown), (x₈, spinUp)) ((x₃, spinDown), (x₄, spinUp)) := fun _ ↦ by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  simp_rw [hL]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- When $\mathcal{G}$ is spin-diagonal and the collective interaction $\mathcal{V}$ conserves
spin sectors, the Dyson equation $\mathcal{S}^{-1} = 1 + \mathcal{V} \mathcal{P}
\mathcal{S}^{-1}$ and $\mathcal{R} = \mathcal{P} \mathcal{S}^{-1}$ force $\mathcal{S}^{-1}$
and $\mathcal{R}$ to conserve spin sectors, yielding `\label{eqgreat}` directly. -/
theorem betheSalpeter_spinFlip_sector_of_dyson {X : Type*} [Fintype X] [DecidableEq X]
    {G : TwoPointField X} {Sinv V R : FourPointKernel X}
    (hG : IsSpinDiagonal G) (hV : IsSpinConservingFourPoint V)
    (hDyson : Sinv = 1 + V * freePairPropagator G * Sinv)
    (hR : R = freePairPropagator G * Sinv) (x₁ x₂ x₃ x₄ : X) :
    R ((x₁, spinDown), (x₂, spinUp)) ((x₃, spinDown), (x₄, spinUp)) =
      freePairPropagator G ((x₁, spinDown), (x₂, spinUp)) ((x₃, spinDown), (x₄, spinUp)) +
        ∑ x₅ : X, ∑ x₆ : X, ∑ x₇ : X, ∑ x₈ : X,
          freePairPropagator G ((x₁, spinDown), (x₂, spinUp)) ((x₅, spinDown), (x₆, spinUp)) *
            V ((x₅, spinDown), (x₆, spinUp)) ((x₇, spinDown), (x₈, spinUp)) *
            R ((x₇, spinDown), (x₈, spinUp)) ((x₃, spinDown), (x₄, spinUp)) := by
  set P := freePairPropagator G
  have hP := isSpinConservingFourPoint_freePairPropagator hG
  have hleft : (1 - V * P) * Sinv = 1 := by
    rw [sub_mul, one_mul]
    calc
      Sinv - V * P * Sinv = (1 + V * P * Sinv) - V * P * Sinv := by nth_rw 1 [hDyson]
      _ = 1 := add_sub_cancel_right 1 _
  have hUnit : IsUnit (1 - V * P) := ⟨⟨1 - V * P, Sinv, hleft, mul_eq_one_comm.mp hleft⟩, rfl⟩
  have hSinv_spin : IsSpinConservingFourPoint Sinv := by
    rw [(Matrix.inv_eq_right_inv hleft).symm]
    exact isSpinConservingFourPoint_inv hUnit
      (isSpinConservingFourPoint_sub isSpinConservingFourPoint_one
        (isSpinConservingFourPoint_mul hV hP))
  have hR_spin : IsSpinConservingFourPoint R := by
    rw [hR]; exact isSpinConservingFourPoint_mul hP hSinv_spin
  have hBSE : R = P + P * V * R := by
    calc
      R = P * Sinv := hR
      _ = P * (1 + V * P * Sinv) := by conv_lhs => rw [hDyson]
      _ = P + P * V * (P * Sinv) := by noncomm_ring
      _ = P + P * V * R := by rw [← hR]
  exact betheSalpeter_spinFlip_sector hP hR_spin hBSE x₁ x₂ x₃ x₄

end Papers.arxiv_2111_00908
