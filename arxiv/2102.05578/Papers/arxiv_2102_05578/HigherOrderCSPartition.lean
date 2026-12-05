module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Hu, Runhong Zong, "$U(1)$-Gauge Field
   Theories on $G_2$-Manifolds", arXiv:2102.05578 (v1), https://arxiv.org/abs/2102.05578.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05578.HigherOrderCS
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential
public import Mathlib.Data.Finsupp.Basic

/-!
# Fourier Mode Expansion, Hodge–Laplacian Operators, and $G_2$ Smooth-Form Subspaces

Formalizes the second half of Section 4 (`main.tex` L1275–1420) of Hu–Zong (`arXiv:2102.05578v1`):

1. **Exact Fourier mode expansion (`main.tex` `\eqref{zss}`, L1275–1318, L1359)**:
   reality condition `IsRealFourierFamily`, Fourier mode actions (`fourierCubicTerm`,
   `fourierQuadTerm`, `fourierGhostTerm`, `fourierAction`, `fourierQuadraticAction`,
   `fourierInteractionAction`), critical background equations `IsCriticalBackground`, the
   symmetric-pair Stokes identity `fourierCubicTerm_symm_sum`, exact expansion
   `fourierAction_expansion_at_critical`, and zero-mode reduction `zeroModeQuadAction_eq`.
2. **Hodge–Laplacian operators and $G_2$ smooth-form subspaces (`main.tex` L1364–1406)**:
   `deltaPhi`, `deltaPhiPrime`, `deltaPhiDoublePrime`, decomposition `deltaPhi_eq_add`,
   orthogonality (`deltaPhiPrime_comp_deltaPhiDoublePrime`,
   `deltaPhiDoublePrime_comp_deltaPhiPrime`), all ten smooth-form subspaces of L1366–1375
   (`closedSmoothForms`, `lambdaTwoA0`, `exactLambdaTwoA0`, `lambdaOneA0`, `lambdaTwoPhi`,
   `exactLambdaTwoPhi`, `lambdaOnePhi`, `lambdaTwoA0Tilde`, `lambdaOneA0Tilde`), quotient
   isomorphisms (`lambdaOneA0QuotEquivExactLambdaTwoA0`, `lambdaOnePhiQuotEquivExactLambdaTwoPhi`),
   and the linear isomorphism `lambdaOneEquivLambdaFour2 : SmoothForm I M ℝ 1 ≃ₗ[ℝ] lambdaFour2 φ`.

## Source correspondence

- `main.tex` L1275–1318, L1359, `\eqref{bg}`–`\eqref{zss}`: `IsRealFourierFamily`,
  `fourierCubicTerm`, `fourierQuadTerm`, `fourierGhostTerm`, `fourierAction`,
  `fourierQuadraticAction`, `fourierInteractionAction`, `IsCriticalBackground`,
  `fourierCubicTerm_symm_sum`, `fourierAction_expansion_at_critical`, `zeroModeQuadAction_eq`.
- `main.tex` L1364–1406: `deltaPhi`, `deltaPhiPrime`, `deltaPhiDoublePrime`, `deltaPhi_eq_add`,
  `deltaPhiPrime_comp_deltaPhiDoublePrime`, `deltaPhiDoublePrime_comp_deltaPhiPrime`,
  `closedSmoothForms`, `lambdaTwoA0`, `exactLambdaTwoA0`, `lambdaOneA0`, `lambdaTwoPhi`,
  `exactLambdaTwoPhi`, `lambdaOnePhi`, `lambdaTwoA0Tilde`, `lambdaOneA0Tilde`,
  `lambdaOneA0QuotEquivExactLambdaTwoA0`, `lambdaOnePhiQuotEquivExactLambdaTwoPhi`,
  `lambdaOneEquivLambdaFour2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_05578

open Bundle FiberBundle Module TauCeti SpecialHolonomy Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

/-! ### Exact Fourier mode expansion at a critical background (`\eqref{zss}`, L1275–1318) -/

section FourierExpansion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private lemma cWedge_comm_1_1' (α β : SmoothForm I M ℂ 1) : cWedge α β = -cWedge β α := by
  apply Subtype.ext; funext x; ext v
  rw [cWedge_apply, cWedge_apply,
    SmoothForm.wedgeWith_comm (ContinuousLinearMap.mul ℝ ℂ) mul_comm α β x v,
    SmoothForm.neg_toRoughForm]
  simp

omit [FiniteDimensional ℝ E] in
private lemma cWedge_comm_2_1' (α : SmoothForm I M ℂ 2) (β : SmoothForm I M ℂ 1) :
    cWedge α β = cWedge β α := by
  apply Subtype.ext; funext x; ext v
  rw [cWedge_apply, cWedge_apply,
    SmoothForm.wedgeWith_comm (ContinuousLinearMap.mul ℝ ℂ) mul_comm α β x v]
  simp

omit [FiniteDimensional ℝ E] in
private lemma cWedge_comm_1_2' (α : SmoothForm I M ℂ 1) (β : SmoothForm I M ℂ 2) :
    cWedge α β = cWedge β α :=
  (cWedge_comm_2_1' β α).symm

omit [FiniteDimensional ℝ E] in
private lemma cWedge_comm_2_2' (α β : SmoothForm I M ℂ 2) : cWedge α β = cWedge β α := by
  apply Subtype.ext; funext x; ext v
  rw [cWedge_apply, cWedge_apply,
    SmoothForm.wedgeWith_comm (ContinuousLinearMap.mul ℝ ℂ) mul_comm α β x v]
  simp [show (-1 : ℝ) ^ (2 * 2) = 1 by norm_num]

omit [FiniteDimensional ℝ E] in
private lemma cWedge_assoc_apply' {a b c : ℕ} (α : SmoothForm I M ℂ a)
    (β : SmoothForm I M ℂ b) (γ : SmoothForm I M ℂ c)
    (x : M) (v : Fin (a + b + c) → TangentSpace I x) :
    (cWedge (cWedge α β) γ).1 x v =
      (cWedge α (cWedge β γ)).1 x (v ∘ Fin.cast (Nat.add_assoc a b c).symm) := by
  rw [cWedge_apply, cWedge_apply, cWedge_apply, cWedge_apply]
  exact SmoothForm.wedgeWith_assoc_apply (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.mul ℝ ℂ) (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.mul ℝ ℂ) (fun u w z ↦ by
      simp only [ContinuousLinearMap.mul_apply']; ring) α β γ x v

omit [FiniteDimensional ℝ E] in
private lemma cWedge_assoc_0_2_2 (α : SmoothForm I M ℂ 0) (β γ : SmoothForm I M ℂ 2) :
    cWedge (cWedge α β) γ = cWedge α (cWedge β γ) := by
  apply Subtype.ext; funext x; ext v; exact cWedge_assoc_apply' α β γ x v

omit [FiniteDimensional ℝ E] in
private lemma cWedge_assoc_0_4_3 (α : SmoothForm I M ℂ 0) (β : SmoothForm I M ℂ 4)
    (γ : SmoothForm I M ℂ 3) :
    cWedge (cWedge α β) γ = cWedge α (cWedge β γ) := by
  apply Subtype.ext; funext x; ext v; exact cWedge_assoc_apply' α β γ x v

omit [FiniteDimensional ℝ E] in
private lemma cWedge_assoc_1_1_2 (α β : SmoothForm I M ℂ 1) (γ : SmoothForm I M ℂ 2) :
    cWedge (cWedge α β) γ = cWedge α (cWedge β γ) := by
  apply Subtype.ext; funext x; ext v; exact cWedge_assoc_apply' α β γ x v

omit [FiniteDimensional ℝ E] in
private lemma cWedge_assoc_1_2_1 (α : SmoothForm I M ℂ 1) (β : SmoothForm I M ℂ 2)
    (γ : SmoothForm I M ℂ 1) :
    cWedge (cWedge α β) γ = cWedge α (cWedge β γ) := by
  apply Subtype.ext; funext x; ext v; exact cWedge_assoc_apply' α β γ x v

omit [FiniteDimensional ℝ E] in
private lemma cWedge_assoc_1_3_3 (α : SmoothForm I M ℂ 1) (β γ : SmoothForm I M ℂ 3) :
    cWedge (cWedge α β) γ = cWedge α (cWedge β γ) := by
  apply Subtype.ext; funext x; ext v; exact cWedge_assoc_apply' α β γ x v

omit [FiniteDimensional ℝ E] in
private lemma mextDerivₗ_csmul {k : ℕ} (c : ℂ) (α : SmoothForm I M ℂ k) :
    mextDerivₗ I k (c • α) = c • mextDerivₗ I k α := by
  have hmap : ∀ {j : ℕ} (η : SmoothForm I M ℂ j),
      c • η = SmoothForm.mapCoeff (ContinuousLinearMap.mul ℝ ℂ c) η := by
    intro j η
    apply Subtype.ext; funext x; ext v
    rw [SmoothForm.smul_toRoughForm, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
    simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousLinearMap.mul_apply', smul_eq_mul]
  rw [hmap α, SmoothForm.mextDerivₗ_mapCoeff, ← hmap]

omit [FiniteDimensional ℝ E] in
private lemma mextDerivₗ_cWedge_0_1' (α : SmoothForm I M ℂ 0) (β : SmoothForm I M ℂ 1) :
    mextDerivₗ I 1 (cWedge α β) =
      cWedge (mextDerivₗ I 0 α) β + cWedge α (mextDerivₗ I 1 β) := by
  apply Subtype.ext; funext x; ext v
  rw [mextDerivₗ_apply, cWedge_apply, SmoothForm.coe_wedgeWith,
    SmoothForm.mextDeriv_wedgeWith_apply]
  simp only [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    cWedge_apply, SmoothForm.coe_wedgeWith, mextDerivₗ_apply, pow_zero, one_smul]
  congr 1

omit [FiniteDimensional ℝ E] in
private lemma mextDerivₗ_cWedge_1_1' (α β : SmoothForm I M ℂ 1) :
    mextDerivₗ I 2 (cWedge α β) =
      cWedge (mextDerivₗ I 1 α) β - cWedge α (mextDerivₗ I 1 β) := by
  apply Subtype.ext; funext x; ext v
  rw [sub_eq_add_neg, mextDerivₗ_apply, cWedge_apply, SmoothForm.coe_wedgeWith,
    SmoothForm.mextDeriv_wedgeWith_apply]
  simp only [SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm, Pi.add_apply, Pi.neg_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
    cWedge_apply, SmoothForm.coe_wedgeWith, mextDerivₗ_apply, pow_one, neg_one_smul ℝ]
  congr 1

omit [FiniteDimensional ℝ E] in
private lemma mextDerivₗ_cWedge_2_1' (α : SmoothForm I M ℂ 2) (β : SmoothForm I M ℂ 1) :
    mextDerivₗ I 3 (cWedge α β) =
      cWedge (mextDerivₗ I 2 α) β + cWedge α (mextDerivₗ I 1 β) := by
  apply Subtype.ext; funext x; ext v
  rw [mextDerivₗ_apply, cWedge_apply, SmoothForm.coe_wedgeWith,
    SmoothForm.mextDeriv_wedgeWith_apply]
  simp only [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    cWedge_apply, SmoothForm.coe_wedgeWith, mextDerivₗ_apply,
    show (-1 : ℝ) ^ 2 = 1 by norm_num, one_smul]
  congr 1

omit [FiniteDimensional ℝ E] in
private lemma mextDerivₗ_cWedge_closed_right_eq' {k l : ℕ} (α : SmoothForm I M ℂ k)
    {β : SmoothForm I M ℂ l} (hβ : mextDerivₗ I l β = 0) (x : M)
    (v : Fin (k + l + 1) → TangentSpace I x) :
    (mextDerivₗ I (k + l) (cWedge α β)).1 x v =
      (cWedge (mextDerivₗ I k α) β).1 x (v ∘ Fin.cast (by omega)) := by
  have h0 : mextDeriv β.1 = 0 := by simpa [mextDerivₗ_apply] using congrArg Subtype.val hβ
  have hz : ∀ w, (0 : TangentSpace I x [⋀^Fin (k + (l + 1))]→L[ℝ] ℂ) w = 0 := fun _ ↦ rfl
  rw [mextDerivₗ_apply, cWedge_apply, SmoothForm.coe_wedgeWith,
    SmoothForm.mextDeriv_wedgeWith_apply, h0, RoughForm.wedgeWith_zero_right]
  simp only [Pi.zero_apply, hz, smul_zero, add_zero, cWedge_apply, SmoothForm.coe_wedgeWith,
    mextDerivₗ_apply]

omit [FiniteDimensional ℝ E] in
private lemma mextDerivₗ_cWedge_closed_right_1_2' (α : SmoothForm I M ℂ 1)
    {β : SmoothForm I M ℂ 2} (hβ : mextDerivₗ I 2 β = 0) :
    mextDerivₗ I 3 (cWedge α β) = cWedge (mextDerivₗ I 1 α) β := by
  apply Subtype.ext; funext x; ext v; exact mextDerivₗ_cWedge_closed_right_eq' α hβ x v

omit [FiniteDimensional ℝ E] in
private lemma mextDerivₗ_cWedge_closed_right_3_3' (α : SmoothForm I M ℂ 3)
    {β : SmoothForm I M ℂ 3} (hβ : mextDerivₗ I 3 β = 0) :
    mextDerivₗ I 6 (cWedge α β) = cWedge (mextDerivₗ I 3 α) β := by
  apply Subtype.ext; funext x; ext v; exact mextDerivₗ_cWedge_closed_right_eq' α hβ x v

/-- Reality condition `\bar{B}_n = B_{-n}` (`main.tex` L1281) on a Fourier mode family
`B : ℤ →₀ SmoothForm I M ℂ 1`. -/
def IsRealFourierFamily (B : ℤ →₀ SmoothForm I M ℂ 1) : Prop :=
  ∀ n : ℤ, SmoothForm.mapCoeff Complex.conjCLE (B n) = B (-n)

/-- Trilinear cubic Chern–Simons Fourier form (`main.tex` L1285, L1313, L1315):
`4πi ∑_{n, m} (n + m) ∫_M B¹_n ∧ d_M B²_m ∧ B³_{-n-m} ∧ φ`. -/
def fourierCubicTerm [CompactSpace M] (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) (B₁ B₂ B₃ : ℤ →₀ SmoothForm I M ℂ 1) : ℂ :=
  let φℂ := SmoothForm.mapCoeff Complex.ofRealCLM φ
  4 * Real.pi * Complex.I *
    ∑ n ∈ B₁.support, ∑ m ∈ B₂.support, ((n + m : ℤ) : ℂ) *
      complexSmoothIntegralTopForm o
        (cWedge (cWedge (cWedge (B₁ n) (mextDerivₗ I 1 (B₂ m))) (B₃ (-n - m))) φℂ)

/-- Bilinear `A₀` kinetic Fourier form (`main.tex` L1286, L1314):
`3 ∑_n ∫_M \mathcal{A}_0 d_M B¹_n ∧ d_M B²_{-n} ∧ φ`. -/
def fourierQuadTerm [CompactSpace M] (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) (A₀ : SmoothForm I M ℂ 0)
    (B₁ B₂ : ℤ →₀ SmoothForm I M ℂ 1) : ℂ :=
  let φℂ := SmoothForm.mapCoeff Complex.ofRealCLM φ
  3 * ∑ n ∈ B₁.support,
    complexSmoothIntegralTopForm o
      (cWedge (cWedge (cWedge A₀ (mextDerivₗ I 1 (B₁ n))) (mextDerivₗ I 1 (B₂ (-n)))) φℂ)

/-- Ghost Fourier kinetic action `S_gh = 2π ∑_n n ∫_M dVol_{g_φ} \bar{c}_n c_n`
(`main.tex` L1286, L1316–1317). -/
def fourierGhostTerm [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (o : Manifold.Orientation I M (Fin 7))
    (cbar c : ℤ →₀ SmoothForm I M ℂ 0) : ℂ :=
  let volℂ := SmoothForm.mapCoeff Complex.ofRealCLM (riemannianVolumeSmoothForm o)
  2 * Real.pi * ∑ n ∈ cbar.support, (n : ℂ) *
    complexSmoothIntegralTopForm o (cWedge (cWedge (cbar n) (c n)) volℂ)

/-- Total Fourier-expanded gauge-fixed action `\mathbf{S}` (`main.tex` L1285–1286). -/
def fourierAction [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) (A₀ : SmoothForm I M ℂ 0)
    (B : ℤ →₀ SmoothForm I M ℂ 1) (cbar c : ℤ →₀ SmoothForm I M ℂ 0) : ℂ :=
  fourierCubicTerm o φ B B B + fourierQuadTerm o φ A₀ B B + fourierGhostTerm o cbar c

/-- Quadratic fluctuation action `\mathbf{S}_q` around a background `B^b`
(`main.tex` L1313–1314, L1317). -/
def fourierQuadraticAction [CompactSpace M] (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) (A₀ : SmoothForm I M ℂ 0)
    (Bb BB : ℤ →₀ SmoothForm I M ℂ 1) : ℂ :=
  let φℂ := SmoothForm.mapCoeff Complex.ofRealCLM φ
  3 * (4 * Real.pi * Complex.I *
        ∑ n ∈ BB.support, ∑ m ∈ Bb.support, ((n + m : ℤ) : ℂ) *
          complexSmoothIntegralTopForm o
            (cWedge (cWedge (cWedge (Bb m) (mextDerivₗ I 1 (BB n))) (BB (-m - n))) φℂ) +
      ∑ n ∈ BB.support,
        complexSmoothIntegralTopForm o
          (cWedge (cWedge (cWedge A₀ (mextDerivₗ I 1 (BB n))) (mextDerivₗ I 1 (BB (-n)))) φℂ))

/-- Cubic interaction action `\mathbf{S}_{int}` (`main.tex` L1315, L1317). -/
def fourierInteractionAction [CompactSpace M] (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) (BB : ℤ →₀ SmoothForm I M ℂ 1) : ℂ :=
  fourierCubicTerm o φ BB BB BB

/-- Critical background equations in Fourier modes
(`main.tex` L1300–1302, `\eqref{bg}`–`\eqref{bgg}`):
1. `∑_{m+n=k} d_M B^b_m ∧ d_M B^b_n ∧ φ = 0` (`\eqref{bg}`),
2. `∑_{m+n=k} n d_M B^b_m ∧ B^b_n ∧ φ = 0` (L1301),
3. `d_M \mathcal{A}_0 ∧ d_M B^b_m ∧ φ = 0` (`\eqref{bgg}`). -/
def IsCriticalBackground (φ : SmoothForm I M ℝ 3) (A₀ : SmoothForm I M ℂ 0)
    (Bb : ℤ →₀ SmoothForm I M ℂ 1) : Prop :=
  (∀ k : ℤ,
    (∑ m ∈ Bb.support,
      cWedge (cWedge (mextDerivₗ I 1 (Bb m)) (mextDerivₗ I 1 (Bb (k - m))))
        (SmoothForm.mapCoeff Complex.ofRealCLM φ)) = 0) ∧
  (∀ k : ℤ,
    (∑ m ∈ Bb.support,
      ((k - m : ℤ) : ℂ) •
        cWedge (cWedge (mextDerivₗ I 1 (Bb m)) (Bb (k - m)))
          (SmoothForm.mapCoeff Complex.ofRealCLM φ)) = 0) ∧
  (∀ m : ℤ,
    cWedge (cWedge (mextDerivₗ I 0 A₀) (mextDerivₗ I 1 (Bb m)))
      (SmoothForm.mapCoeff Complex.ofRealCLM φ) = 0)

omit [FiniteDimensional ℝ E] in
/-- Unfolding characterization of `IsCriticalBackground`. -/
theorem isCriticalBackground_def (φ : SmoothForm I M ℝ 3) (A₀ : SmoothForm I M ℂ 0)
    (Bb : ℤ →₀ SmoothForm I M ℂ 1) :
    IsCriticalBackground φ A₀ Bb ↔
      (∀ k : ℤ,
        (∑ m ∈ Bb.support,
          cWedge (cWedge (mextDerivₗ I 1 (Bb m)) (mextDerivₗ I 1 (Bb (k - m))))
            (SmoothForm.mapCoeff Complex.ofRealCLM φ)) = 0) ∧
      (∀ k : ℤ,
        (∑ m ∈ Bb.support,
          ((k - m : ℤ) : ℂ) •
            cWedge (cWedge (mextDerivₗ I 1 (Bb m)) (Bb (k - m)))
              (SmoothForm.mapCoeff Complex.ofRealCLM φ)) = 0) ∧
      (∀ m : ℤ,
        cWedge (cWedge (mextDerivₗ I 0 A₀) (mextDerivₗ I 1 (Bb m)))
          (SmoothForm.mapCoeff Complex.ofRealCLM φ) = 0) :=
  Iff.rfl

private lemma fourierCubicTerm_eq_sum_of_subset [CompactSpace M]
    (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3)
    (B₁ B₂ B₃ : ℤ →₀ SmoothForm I M ℂ 1) {S₁ S₂ : Finset ℤ}
    (hS₁ : B₁.support ⊆ S₁) (hS₂ : B₂.support ⊆ S₂) :
    fourierCubicTerm o φ B₁ B₂ B₃ =
      4 * Real.pi * Complex.I *
        ∑ n ∈ S₁, ∑ m ∈ S₂, ((n + m : ℤ) : ℂ) *
          complexSmoothIntegralTopForm o
            (cWedge (cWedge (cWedge (B₁ n) (mextDerivₗ I 1 (B₂ m))) (B₃ (-n - m)))
              (SmoothForm.mapCoeff Complex.ofRealCLM φ)) := by
  dsimp only [fourierCubicTerm]
  congr 1
  have hinner (n : ℤ) :
      ∑ m ∈ B₂.support, ((n + m : ℤ) : ℂ) *
        complexSmoothIntegralTopForm o
          (cWedge (cWedge (cWedge (B₁ n) (mextDerivₗ I 1 (B₂ m))) (B₃ (-n - m)))
            (SmoothForm.mapCoeff Complex.ofRealCLM φ)) =
      ∑ m ∈ S₂, ((n + m : ℤ) : ℂ) *
        complexSmoothIntegralTopForm o
          (cWedge (cWedge (cWedge (B₁ n) (mextDerivₗ I 1 (B₂ m))) (B₃ (-n - m)))
            (SmoothForm.mapCoeff Complex.ofRealCLM φ)) := by
    rw [Finset.sum_subset hS₂]
    intro m _ hm
    have hBm : B₂ m = 0 := Finsupp.notMem_support_iff.mp hm
    simp only [hBm, map_zero, LinearMap.zero_apply, mul_zero]
  simp_rw [hinner]
  rw [Finset.sum_subset hS₁]
  intro n _ hn
  have hBn : B₁ n = 0 := Finsupp.notMem_support_iff.mp hn
  simp only [hBn, map_zero, LinearMap.zero_apply, mul_zero, Finset.sum_const_zero]

private lemma fourierQuadTerm_eq_sum_of_subset [CompactSpace M]
    (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3)
    (A₀ : SmoothForm I M ℂ 0) (B₁ B₂ : ℤ →₀ SmoothForm I M ℂ 1) {S : Finset ℤ}
    (hS : B₁.support ⊆ S) :
    fourierQuadTerm o φ A₀ B₁ B₂ =
      3 * ∑ n ∈ S,
        complexSmoothIntegralTopForm o
          (cWedge (cWedge (cWedge A₀ (mextDerivₗ I 1 (B₁ n))) (mextDerivₗ I 1 (B₂ (-n))))
            (SmoothForm.mapCoeff Complex.ofRealCLM φ)) := by
  dsimp only [fourierQuadTerm]
  congr 1
  rw [Finset.sum_subset hS]
  intro n _ hn
  have hBn : B₁ n = 0 := Finsupp.notMem_support_iff.mp hn
  simp only [hBn, map_zero, LinearMap.zero_apply]

private lemma fourierCubicTerm_expand [CompactSpace M]
    (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3)
    (U V : ℤ →₀ SmoothForm I M ℂ 1) (c : ℂ) :
    fourierCubicTerm o φ (U + c • V) (U + c • V) (U + c • V) =
      fourierCubicTerm o φ U U U +
      c * (fourierCubicTerm o φ V U U + fourierCubicTerm o φ U V U + fourierCubicTerm o φ U U V) +
      c ^ 2 *
        (fourierCubicTerm o φ U V V + fourierCubicTerm o φ V U V + fourierCubicTerm o φ V V U) +
      c ^ 3 * fourierCubicTerm o φ V V V := by
  let S := (U + c • V).support ∪ U.support ∪ V.support
  have hS0 : (U + c • V).support ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have hS1 : U.support ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have hS2 : V.support ⊆ S := Finset.subset_union_right
  simp only [fourierCubicTerm_eq_sum_of_subset o φ _ _ _ hS0 hS0,
    fourierCubicTerm_eq_sum_of_subset o φ _ _ _ hS1 hS1,
    fourierCubicTerm_eq_sum_of_subset o φ _ _ _ hS2 hS1,
    fourierCubicTerm_eq_sum_of_subset o φ _ _ _ hS1 hS2,
    fourierCubicTerm_eq_sum_of_subset o φ _ _ _ hS2 hS2,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, map_add, map_smul,
    mextDerivₗ_csmul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

private lemma fourierQuadTerm_expand [CompactSpace M]
    (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3)
    (A₀ : SmoothForm I M ℂ 0) (U V : ℤ →₀ SmoothForm I M ℂ 1) (c : ℂ) :
    fourierQuadTerm o φ A₀ (U + c • V) (U + c • V) =
      fourierQuadTerm o φ A₀ U U +
      c * (fourierQuadTerm o φ A₀ U V + fourierQuadTerm o φ A₀ V U) +
      c ^ 2 * fourierQuadTerm o φ A₀ V V := by
  let S := (U + c • V).support ∪ U.support ∪ V.support
  have hS0 : (U + c • V).support ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have hS1 : U.support ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have hS2 : V.support ⊆ S := Finset.subset_union_right
  simp only [fourierQuadTerm_eq_sum_of_subset o φ A₀ _ _ hS0,
    fourierQuadTerm_eq_sum_of_subset o φ A₀ _ _ hS1,
    fourierQuadTerm_eq_sum_of_subset o φ A₀ _ _ hS2,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, map_add, map_smul,
    mextDerivₗ_csmul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

private lemma fourierQuadTerm_comm [CompactSpace M]
    (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3)
    (A₀ : SmoothForm I M ℂ 0) (B₁ B₂ : ℤ →₀ SmoothForm I M ℂ 1) :
    fourierQuadTerm o φ A₀ B₁ B₂ = fourierQuadTerm o φ A₀ B₂ B₁ := by
  let S := B₁.support ∪ B₂.support
  let S' := S ∪ S.image Neg.neg
  have hS1 : B₁.support ⊆ S' := Finset.subset_union_left.trans Finset.subset_union_left
  have hS2 : B₂.support ⊆ S' := Finset.subset_union_right.trans Finset.subset_union_left
  have hneg_mem {n : ℤ} (hn : n ∈ S') : -n ∈ S' := by
    rcases Finset.mem_union.mp hn with h1 | h2
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1)
    · rcases Finset.mem_image.mp h2 with ⟨k, hk, rfl⟩
      rw [neg_neg]
      exact Finset.mem_union_left _ hk
  rw [fourierQuadTerm_eq_sum_of_subset o φ A₀ B₁ B₂ hS1,
      fourierQuadTerm_eq_sum_of_subset o φ A₀ B₂ B₁ hS2]
  congr 1
  refine Finset.sum_bij (fun n _ ↦ -n) (fun _ hn ↦ hneg_mem hn)
    (fun _ _ _ _ h ↦ neg_inj.mp h) (fun b hb ↦ ⟨-b, hneg_mem hb, neg_neg b⟩) fun n _ ↦ ?_
  rw [neg_neg]; congr 1
  rw [cWedge_assoc_0_2_2 A₀ (mextDerivₗ I 1 (B₁ n)) (mextDerivₗ I 1 (B₂ (-n))),
    cWedge_comm_2_2' (mextDerivₗ I 1 (B₁ n)),
    ← cWedge_assoc_0_2_2 A₀ (mextDerivₗ I 1 (B₂ (-n))) (mextDerivₗ I 1 (B₁ n))]

omit [FiniteDimensional ℝ E] in
private lemma mextDerivₗ_cWedge_triple_phi {φℂ : SmoothForm I M ℂ 3}
    (hφℂ : mextDerivₗ I 3 φℂ = 0) (α β γ : SmoothForm I M ℂ 1) :
    mextDerivₗ I 6 (cWedge (cWedge (cWedge α β) γ) φℂ) =
      cWedge (cWedge (cWedge (mextDerivₗ I 1 α) β) γ) φℂ -
      cWedge (cWedge (cWedge α (mextDerivₗ I 1 β)) γ) φℂ +
      cWedge (cWedge (cWedge α β) (mextDerivₗ I 1 γ)) φℂ := by
  rw [mextDerivₗ_cWedge_closed_right_3_3' _ hφℂ, mextDerivₗ_cWedge_2_1',
    mextDerivₗ_cWedge_1_1']
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]

private lemma sum_sq_eq_sum_T {S1 : Finset ℤ} (f : ℤ × ℤ → ℂ)
    (hf : ∀ x : ℤ × ℤ, ¬ (x.1 ∈ S1 ∧ x.2 ∈ S1 ∧ -x.1 - x.2 ∈ S1) → f x = 0) :
    ∑ x ∈ S1 ×ˢ S1, f x =
      ∑ x ∈ (S1 ×ˢ S1).filter (fun nm : ℤ × ℤ ↦ -nm.1 - nm.2 ∈ S1), f x := by
  refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro x _ hx
  exact hf x fun ⟨h1, h2, h3⟩ ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, h3⟩)

private lemma finset_cubic_symm_sum {S1 : Finset ℤ} (c : ℂ)
    (P1 P2 P3 : ℤ → ℤ → ℂ)
    (hswap3 : ∀ n m : ℤ, P3 n m = -P1 (-n - m) m)
    (hstokes2 : ∀ n m : ℤ, P2 n m = P1 m n - P1 m (-n - m))
    (hzero1 : ∀ x : ℤ × ℤ, ¬ (x.1 ∈ S1 ∧ x.2 ∈ S1 ∧ -x.1 - x.2 ∈ S1) → P1 x.1 x.2 = 0)
    (hzero3 : ∀ x : ℤ × ℤ, ¬ (x.1 ∈ S1 ∧ x.2 ∈ S1 ∧ -x.1 - x.2 ∈ S1) → P3 x.1 x.2 = 0) :
    c * (∑ n ∈ S1, ∑ m ∈ S1, ((n + m : ℤ) : ℂ) * P1 n m) +
      c * (∑ n ∈ S1, ∑ m ∈ S1, ((n + m : ℤ) : ℂ) * P2 n m) +
      c * (∑ n ∈ S1, ∑ m ∈ S1, ((n + m : ℤ) : ℂ) * P3 n m) =
    3 * (c * (∑ n ∈ S1, ∑ m ∈ S1, ((n + m : ℤ) : ℂ) * P1 n m)) := by
  let T := (S1 ×ˢ S1).filter (fun nm : ℤ × ℤ ↦ -nm.1 - nm.2 ∈ S1)
  have hsum3 :
      ∑ n ∈ S1, ∑ m ∈ S1, ((n + m : ℤ) : ℂ) * P3 n m =
        ∑ p ∈ S1, ∑ q ∈ S1, (p : ℂ) * P1 p q := by
    rw [← Finset.sum_product', ← Finset.sum_product', sum_sq_eq_sum_T, sum_sq_eq_sum_T]
    · refine Finset.sum_bij (fun x _ ↦ (-x.1 - x.2, x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨⟨h1, h2⟩, h3⟩ := by simpa [T] using hx
        have heq : -(-x.1 - x.2) - x.2 = x.1 := by ring
        simpa [T, heq] using ⟨⟨h3, h2⟩, h1⟩
      · intro x _ y _ hxy
        have h1 := (Prod.mk.inj hxy).1; have h2 := (Prod.mk.inj hxy).2; ext <;> omega
      · intro y hy
        obtain ⟨⟨h1, h2⟩, h3⟩ := by simpa [T] using hy
        refine ⟨(-y.1 - y.2, y.2), ?_, by ext <;> dsimp; ring⟩
        have heq : -(-y.1 - y.2) - y.2 = y.1 := by ring
        simpa [T, heq] using ⟨⟨h3, h2⟩, h1⟩
      · intro x _; rw [hswap3 x.1 x.2]; push_cast; ring
    · intro x hx; rw [hzero1 x hx, mul_zero]
    · intro x hx; rw [hzero3 x hx, mul_zero]
  have hsum2 :
      ∑ n ∈ S1, ∑ m ∈ S1, ((n + m : ℤ) : ℂ) * P2 n m =
        (∑ p ∈ S1, ∑ q ∈ S1, ((p + q : ℤ) : ℂ) * P1 p q) +
          ∑ p ∈ S1, ∑ q ∈ S1, (q : ℂ) * P1 p q := by
    simp_rw [hstokes2, mul_sub, Finset.sum_sub_distrib]
    rw [sub_eq_add_neg]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by rw [add_comm]
    · rw [← Finset.sum_product', ← Finset.sum_product', sum_sq_eq_sum_T,
        sum_sq_eq_sum_T, ← Finset.sum_neg_distrib]
      · refine Finset.sum_bij (fun x _ ↦ (x.2, -x.1 - x.2)) ?_ ?_ ?_ ?_
        · intro x hx
          obtain ⟨⟨h1, h2⟩, h3⟩ := by simpa [T] using hx
          have heq : -x.2 - (-x.1 - x.2) = x.1 := by ring
          simpa [T, heq] using ⟨⟨h2, h3⟩, h1⟩
        · intro x _ y _ hxy
          have h1 := (Prod.mk.inj hxy).1; have h2 := (Prod.mk.inj hxy).2; ext <;> omega
        · intro y hy
          obtain ⟨⟨h1, h2⟩, h3⟩ := by simpa [T] using hy
          refine ⟨(-y.1 - y.2, y.1), ?_, by ext <;> dsimp; ring⟩
          have heq : -(-y.1 - y.2) - y.1 = y.2 := by ring
          simpa [T, heq] using ⟨⟨h3, h1⟩, h2⟩
        · intro x _; push_cast; ring
      · intro x hx; rw [hzero1 x hx, mul_zero]
      · intro x hx
        have hnot : ¬ (x.2 ∈ S1 ∧ -x.1 - x.2 ∈ S1 ∧ -x.2 - (-x.1 - x.2) ∈ S1) := by
          have heq : -x.2 - (-x.1 - x.2) = x.1 := by ring
          rw [heq]; tauto
        rw [hzero1 (x.2, -x.1 - x.2) hnot, mul_zero]
  rw [hsum2, hsum3]
  have hcombine :
      (∑ p ∈ S1, ∑ q ∈ S1, (q : ℂ) * P1 p q) +
        (∑ p ∈ S1, ∑ q ∈ S1, (p : ℂ) * P1 p q) =
      ∑ p ∈ S1, ∑ q ∈ S1, ((p + q : ℤ) : ℂ) * P1 p q := by
    simp only [← Finset.sum_add_distrib, Int.cast_add]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  linear_combination c * hcombine

omit [FiniteDimensional ℝ E] in
private lemma cWedge_swap_outer_1_2_1_3 (α : SmoothForm I M ℂ 1) (β : SmoothForm I M ℂ 2)
    (γ : SmoothForm I M ℂ 1) (δ : SmoothForm I M ℂ 3) :
    cWedge (cWedge (cWedge α β) γ) δ = -cWedge (cWedge (cWedge γ β) α) δ := by
  calc cWedge (cWedge (cWedge α β) γ) δ
      = cWedge (cWedge α (cWedge γ β)) δ := by
          rw [cWedge_assoc_1_2_1 α β γ, cWedge_comm_2_1']
    _ = -cWedge (cWedge (cWedge γ α) β) δ := by
          rw [← cWedge_assoc_1_1_2 α γ β, cWedge_comm_1_1']
          simp only [map_neg, LinearMap.neg_apply]
    _ = -cWedge (cWedge (cWedge γ β) α) δ := by
          congr 1
          rw [cWedge_assoc_1_1_2 γ α β, cWedge_comm_1_2', ← cWedge_assoc_1_2_1 γ β α]

omit [FiniteDimensional ℝ E] in
private lemma cWedge_swap_assoc_1_1_2_3 (α β : SmoothForm I M ℂ 1) (γ : SmoothForm I M ℂ 2)
    (δ : SmoothForm I M ℂ 3) :
    cWedge (cWedge (cWedge α β) γ) δ = -cWedge β (cWedge (cWedge α γ) δ) := by
  rw [cWedge_comm_1_1' α β, map_neg, LinearMap.neg_apply, map_neg, LinearMap.neg_apply]
  congr 1
  rw [cWedge_assoc_1_1_2 β α γ, cWedge_assoc_1_3_3 β (cWedge α γ) δ]

/-- **Symmetric-pair Stokes identity for the cubic Chern–Simons Fourier form**:
on a closed oriented $7$-manifold `M` with `d_M φ = 0`, for any two mode families `U, V`,
`T(U, V, V) + T(V, U, V) + T(V, V, U) = 3 T(U, V, V)`. -/
theorem fourierCubicTerm_symm_sum [BoundarylessManifold I M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] (o : Manifold.Orientation I M (Fin 7))
    {φ : SmoothForm I M ℝ 3} (hφ : mextDerivₗ I 3 φ = 0)
    (U V : ℤ →₀ SmoothForm I M ℂ 1) :
    fourierCubicTerm o φ U V V + fourierCubicTerm o φ V U V + fourierCubicTerm o φ V V U =
      3 * fourierCubicTerm o φ U V V := by
  let φℂ := SmoothForm.mapCoeff Complex.ofRealCLM φ
  have hφℂ : mextDerivₗ I 3 φℂ = 0 := by
    dsimp only [φℂ]; rw [SmoothForm.mextDerivₗ_mapCoeff, hφ, map_zero]
  obtain ⟨S1, hUS1, hVS1⟩ : ∃ S1 : Finset ℤ, U.support ⊆ S1 ∧ V.support ⊆ S1 :=
    ⟨U.support ∪ V.support, Finset.subset_union_left, Finset.subset_union_right⟩
  let pairInt (X Y Z : ℤ →₀ SmoothForm I M ℂ 1) (n m : ℤ) : ℂ :=
    complexSmoothIntegralTopForm o
      (cWedge (cWedge (cWedge (X n) (mextDerivₗ I 1 (Y m))) (Z (-n - m))) φℂ)
  have hswap3 : ∀ n m : ℤ, pairInt V V U n m = -pairInt U V V (-n - m) m := by
    intro n m; dsimp only [pairInt]
    have hneg : -(-n - m) - m = n := by ring
    rw [hneg, cWedge_swap_outer_1_2_1_3, map_neg]
  have hstokes2 : ∀ n m : ℤ,
      pairInt V U V n m = pairInt U V V m n - pairInt U V V m (-n - m) := by
    intro n m
    have hs := congrArg (complexSmoothIntegralTopForm o)
      (mextDerivₗ_cWedge_triple_phi hφℂ (V n) (U m) (V (-n - m)))
    rw [complexSmoothIntegralTopForm_mextDerivₗ, map_add, map_sub] at hs
    have ht1 : cWedge (cWedge (cWedge (mextDerivₗ I 1 (V n)) (U m)) (V (-n - m))) φℂ =
        cWedge (cWedge (cWedge (U m) (mextDerivₗ I 1 (V n))) (V (-m - n))) φℂ := by
      have hnm : -n - m = -m - n := by ring
      rw [hnm, cWedge_comm_2_1']
    have ht3 : cWedge (cWedge (cWedge (V n) (U m)) (mextDerivₗ I 1 (V (-n - m)))) φℂ =
        -cWedge (cWedge (cWedge (U m) (mextDerivₗ I 1 (V (-n - m)))) (V (-m - (-n - m)))) φℂ := by
      have hm : -m - (-n - m) = n := by ring
      rw [hm, cWedge_comm_1_1' (V n) (U m), map_neg, LinearMap.neg_apply, map_neg,
        LinearMap.neg_apply]
      congr 1
      rw [cWedge_assoc_1_1_2 (U m) (V n) (mextDerivₗ I 1 (V (-n - m))), cWedge_comm_1_2' (V n),
        ← cWedge_assoc_1_2_1 (U m) (mextDerivₗ I 1 (V (-n - m))) (V n)]
    rw [ht1, ht3, map_neg] at hs
    dsimp only [pairInt]
    linear_combination hs
  have hzero_of : ∀ (X Y Z : ℤ →₀ SmoothForm I M ℂ 1) (hX : X.support ⊆ S1) (hY : Y.support ⊆ S1)
      (hZ : Z.support ⊆ S1) (x : ℤ × ℤ),
      ¬ (x.1 ∈ S1 ∧ x.2 ∈ S1 ∧ -x.1 - x.2 ∈ S1) → pairInt X Y Z x.1 x.2 = 0 := by
    intro X Y Z hX hY hZ x hx
    dsimp only [pairInt]
    by_cases h1 : x.1 ∈ S1
    · by_cases h2 : x.2 ∈ S1
      · have h3 : -x.1 - x.2 ∉ S1 := fun h3 ↦ hx ⟨h1, h2, h3⟩
        have hZ0 : Z (-x.1 - x.2) = 0 := Finsupp.notMem_support_iff.mp fun hm ↦ h3 (hZ hm)
        simp only [hZ0, map_zero, LinearMap.zero_apply]
      · have hY0 : Y x.2 = 0 := Finsupp.notMem_support_iff.mp fun hm ↦ h2 (hY hm)
        simp only [hY0, map_zero, LinearMap.zero_apply]
    · have hX0 : X x.1 = 0 := Finsupp.notMem_support_iff.mp fun hm ↦ h1 (hX hm)
      simp only [hX0, map_zero, LinearMap.zero_apply]
  rw [fourierCubicTerm_eq_sum_of_subset o φ U V V hUS1 hVS1,
      fourierCubicTerm_eq_sum_of_subset o φ V U V hVS1 hUS1,
      fourierCubicTerm_eq_sum_of_subset o φ V V U hVS1 hVS1]
  exact finset_cubic_symm_sum (S1 := S1) (4 * Real.pi * Complex.I)
    (pairInt U V V) (pairInt V U V) (pairInt V V U) hswap3 hstokes2
    (hzero_of U V V hUS1 hVS1 hVS1) (hzero_of V V U hVS1 hVS1 hUS1)

private lemma fourierCubicTerm_eq_zero_of_critical [CompactSpace M]
    (o : Manifold.Orientation I M (Fin 7))
    {φ : SmoothForm I M ℝ 3} {A₀ : SmoothForm I M ℂ 0} {Bb : ℤ →₀ SmoothForm I M ℂ 1}
    (hcrit : IsCriticalBackground φ A₀ Bb) (X : ℤ →₀ SmoothForm I M ℂ 1) :
    fourierCubicTerm o φ X Bb Bb = 0 := by
  let φℂ := SmoothForm.mapCoeff Complex.ofRealCLM φ
  dsimp only [fourierCubicTerm]
  rw [Finset.sum_eq_zero fun n _ ↦ ?_, mul_zero]
  have hmode := hcrit.2.1 (-n)
  have hcomm_sum :
      (∑ m ∈ Bb.support, ((n + m : ℤ) : ℂ) *
        complexSmoothIntegralTopForm o
          (cWedge (cWedge (cWedge (X n) (mextDerivₗ I 1 (Bb m))) (Bb (-n - m))) φℂ)) =
      -complexSmoothIntegralTopForm o (cWedge (X n)
        (∑ m ∈ Bb.support, ((-n - m : ℤ) : ℂ) •
          cWedge (cWedge (mextDerivₗ I 1 (Bb m)) (Bb (-n - m))) φℂ)) := by
    simp only [map_sum, map_smul, smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcoef : ((n + m : ℤ) : ℂ) = -((-n - m : ℤ) : ℂ) := by push_cast; ring
    rw [hcoef, cWedge_assoc_1_2_1 (X n) (mextDerivₗ I 1 (Bb m)) (Bb (-n - m)),
      cWedge_assoc_1_3_3 (X n) (cWedge (mextDerivₗ I 1 (Bb m)) (Bb (-n - m))) φℂ]
    ring
  rw [hcomm_sum, hmode]
  simp only [map_zero, neg_zero]

private lemma fourierQuadTerm_eq_zero_of_critical_diag [CompactSpace M]
    (o : Manifold.Orientation I M (Fin 7))
    {φ : SmoothForm I M ℝ 3} {A₀ : SmoothForm I M ℂ 0} {Bb : ℤ →₀ SmoothForm I M ℂ 1}
    (hcrit : IsCriticalBackground φ A₀ Bb) :
    fourierQuadTerm o φ A₀ Bb Bb = 0 := by
  let φℂ := SmoothForm.mapCoeff Complex.ofRealCLM φ
  dsimp only [fourierQuadTerm]
  have hsum0 :
      ∑ n ∈ Bb.support, complexSmoothIntegralTopForm o
          (cWedge (cWedge (cWedge A₀ (mextDerivₗ I 1 (Bb n))) (mextDerivₗ I 1 (Bb (-n)))) φℂ) =
      complexSmoothIntegralTopForm o (cWedge A₀
        (∑ n ∈ Bb.support,
          cWedge (cWedge (mextDerivₗ I 1 (Bb n)) (mextDerivₗ I 1 (Bb (0 - n)))) φℂ)) := by
    simp only [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ by
      rw [zero_sub, cWedge_assoc_0_2_2 A₀ (mextDerivₗ I 1 (Bb n)) (mextDerivₗ I 1 (Bb (-n))),
        cWedge_assoc_0_4_3 A₀ (cWedge (mextDerivₗ I 1 (Bb n)) (mextDerivₗ I 1 (Bb (-n)))) φℂ]
  rw [hsum0, hcrit.1 0]
  simp only [map_zero, mul_zero]

private lemma fourierQuadTerm_eq_zero_of_critical_cross [BoundarylessManifold I M] [CompactSpace M]
    [T2Space M] [SigmaCompactSpace M] (o : Manifold.Orientation I M (Fin 7))
    {φ : SmoothForm I M ℝ 3} (hφ : mextDerivₗ I 3 φ = 0)
    {A₀ : SmoothForm I M ℂ 0} {Bb : ℤ →₀ SmoothForm I M ℂ 1}
    (hcrit : IsCriticalBackground φ A₀ Bb) (BB : ℤ →₀ SmoothForm I M ℂ 1) :
    fourierQuadTerm o φ A₀ BB Bb = 0 := by
  let φℂ := SmoothForm.mapCoeff Complex.ofRealCLM φ
  have hφℂ : mextDerivₗ I 3 φℂ = 0 := by
    dsimp only [φℂ]; rw [SmoothForm.mextDerivₗ_mapCoeff, hφ, map_zero]
  dsimp only [fourierQuadTerm]
  rw [Finset.sum_eq_zero fun n _ ↦ ?_, mul_zero]
  have hddB : mextDerivₗ I 2 (mextDerivₗ I 1 (Bb (-n))) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 1) (Bb (-n))
  have hex :
      mextDerivₗ I 6 (cWedge (cWedge (cWedge A₀ (BB n)) (mextDerivₗ I 1 (Bb (-n)))) φℂ) =
        cWedge (cWedge (cWedge (mextDerivₗ I 0 A₀) (BB n)) (mextDerivₗ I 1 (Bb (-n)))) φℂ +
        cWedge (cWedge (cWedge A₀ (mextDerivₗ I 1 (BB n))) (mextDerivₗ I 1 (Bb (-n)))) φℂ := by
    rw [mextDerivₗ_cWedge_closed_right_3_3' _ hφℂ,
      mextDerivₗ_cWedge_closed_right_1_2' _ hddB, mextDerivₗ_cWedge_0_1']
    simp only [map_add, LinearMap.add_apply]
  have hs := congrArg (complexSmoothIntegralTopForm o) hex
  rw [complexSmoothIntegralTopForm_mextDerivₗ, map_add] at hs
  have hcrit_n :
      cWedge (cWedge (cWedge (mextDerivₗ I 0 A₀) (BB n)) (mextDerivₗ I 1 (Bb (-n)))) φℂ = 0 := by
    rw [cWedge_swap_assoc_1_1_2_3, hcrit.2.2 (-n)]
    simp only [map_zero, neg_zero]
  rw [hcrit_n, map_zero, zero_add] at hs
  exact hs.symm

/-- **Exact Fourier mode expansion around a critical background (`\eqref{zss}`,
`main.tex` L1313–1317)**: at any critical background `(A₀, B^b)` satisfying
`IsCriticalBackground φ A₀ Bb`, expanding `B = B^b + λ • 𝔹` cancels the `O(1)` and `O(λ)` terms
identically and yields
`fourierAction o φ A₀ (Bb + lam • BB) cbar c = lam ^ 2 * fourierQuadraticAction o φ A₀ Bb BB +
lam ^ 3 * fourierInteractionAction o φ BB + fourierGhostTerm o cbar c`. -/
theorem fourierAction_expansion_at_critical [BoundarylessManifold I M] [CompactSpace M]
    [T2Space M] [SigmaCompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (o : Manifold.Orientation I M (Fin 7))
    {φ : SmoothForm I M ℝ 3} (hφ : mextDerivₗ I 3 φ = 0)
    {A₀ : SmoothForm I M ℂ 0} {Bb : ℤ →₀ SmoothForm I M ℂ 1}
    (hcrit : IsCriticalBackground φ A₀ Bb)
    (BB : ℤ →₀ SmoothForm I M ℂ 1) (cbar c : ℤ →₀ SmoothForm I M ℂ 0) (lam : ℂ) :
    fourierAction o φ A₀ (Bb + lam • BB) cbar c =
      lam ^ 2 * fourierQuadraticAction o φ A₀ Bb BB +
        lam ^ 3 * fourierInteractionAction o φ BB +
        fourierGhostTerm o cbar c := by
  have hquad_action :
      fourierQuadraticAction o φ A₀ Bb BB =
        3 * fourierCubicTerm o φ Bb BB BB + fourierQuadTerm o φ A₀ BB BB := by
    dsimp only [fourierQuadraticAction, fourierCubicTerm, fourierQuadTerm]
    rw [Finset.sum_comm]
    have hswap :
        ∑ n ∈ Bb.support, ∑ m ∈ BB.support, ((m + n : ℤ) : ℂ) *
          complexSmoothIntegralTopForm o
            (cWedge (cWedge (cWedge (Bb n) (mextDerivₗ I 1 (BB m))) (BB (-n - m)))
              (SmoothForm.mapCoeff Complex.ofRealCLM φ)) =
        ∑ n ∈ Bb.support, ∑ m ∈ BB.support, ((n + m : ℤ) : ℂ) *
          complexSmoothIntegralTopForm o
            (cWedge (cWedge (cWedge (Bb n) (mextDerivₗ I 1 (BB m))) (BB (-n - m)))
              (SmoothForm.mapCoeff Complex.ofRealCLM φ)) :=
      Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by rw [add_comm]
    rw [hswap]; ring
  dsimp only [fourierAction, fourierInteractionAction]
  rw [fourierCubicTerm_expand, fourierQuadTerm_expand,
    fourierQuadTerm_comm o φ A₀ Bb BB,
    fourierQuadTerm_eq_zero_of_critical_diag o hcrit,
    fourierQuadTerm_eq_zero_of_critical_cross o hφ hcrit BB, hquad_action]
  have hOlam :
      fourierCubicTerm o φ BB Bb Bb + fourierCubicTerm o φ Bb BB Bb +
        fourierCubicTerm o φ Bb Bb BB = 0 := by
    rw [fourierCubicTerm_symm_sum o hφ BB Bb,
      fourierCubicTerm_eq_zero_of_critical o hcrit BB, mul_zero]
  linear_combination
    fourierCubicTerm_eq_zero_of_critical o hcrit Bb + lam * hOlam +
      lam ^ 2 * fourierCubicTerm_symm_sum o hφ Bb BB

/-- Zero-mode restriction of `fourierQuadraticAction` (`main.tex` L1359): when `BB` is supported
at `n = 0`, the cubic `n + m = 0` term vanishes and only `3 ∫_M \mathcal{A}_0 d_M 𝔹_0 ∧ d_M 𝔹_0 ∧ φ`
survives. -/
theorem zeroModeQuadAction_eq [CompactSpace M] (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) (A₀ : SmoothForm I M ℂ 0)
    (Bb : ℤ →₀ SmoothForm I M ℂ 1) (BB₀ : SmoothForm I M ℂ 1) :
    fourierQuadraticAction o φ A₀ Bb (Finsupp.single 0 BB₀) =
      3 * complexSmoothIntegralTopForm o
        (cWedge (cWedge (cWedge A₀ (mextDerivₗ I 1 BB₀)) (mextDerivₗ I 1 BB₀))
          (SmoothForm.mapCoeff Complex.ofRealCLM φ)) := by
  dsimp only [fourierQuadraticAction]
  by_cases h0 : BB₀ = 0
  · subst h0
    simp only [Finsupp.single_zero, Finsupp.support_zero, Finset.sum_empty, map_zero,
      LinearMap.zero_apply, mul_zero, add_zero]
  · rw [Finsupp.support_single _ h0, Finset.sum_singleton, Finset.sum_singleton]
    rw [Finset.sum_eq_zero (s := Bb.support) fun m _ ↦ ?_, mul_zero, zero_add]
    · simp only [neg_zero, Finsupp.single_eq_same]
    · by_cases hm : m = 0
      · subst hm
        simp only [add_zero, Int.cast_zero, zero_mul]
      · rw [Finsupp.single_eq_of_ne (show -m - 0 ≠ 0 by omega)]
        simp only [map_zero, LinearMap.zero_apply, mul_zero]

end FourierExpansion

/-! ### Hodge–Laplacian operators and $G_2$ smooth-form subspaces (`main.tex` L1364–1406) -/

section HodgeLaplacianOperators

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Hodge Laplacian `Δ_φ = d† d + d d†` on `k`-forms on an oriented Riemannian $7$-manifold
(`main.tex` L1365). -/
def deltaPhi (o : Manifold.Orientation I M (Fin 7)) {k l : ℕ} (hkl : k + l = 7) :
    SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ k :=
  SmoothForm.hodgeLaplacian o hkl

/-- Co-exact part `Δ'_φ = d† d` of the Hodge Laplacian on `k`-forms (`main.tex` L1365). -/
def deltaPhiPrime (o : Manifold.Orientation I M (Fin 7)) {k l : ℕ} (hkl : k + l = 7) :
    SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ k :=
  match l, hkl with
  | 0, _ => 0
  | l' + 1, _ => SmoothForm.codifferential o (show k + 1 + l' = 7 by omega) ∘ₗ mextDerivₗ I k

/-- Exact part `Δ''_φ = d d†` of the Hodge Laplacian on `k`-forms (`main.tex` L1365). -/
def deltaPhiDoublePrime (o : Manifold.Orientation I M (Fin 7)) {k l : ℕ} (hkl : k + l = 7) :
    SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ k :=
  match k, hkl with
  | 0, _ => 0
  | k' + 1, hkl => mextDerivₗ I k' ∘ₗ SmoothForm.codifferential o hkl

/-- Decomposition `Δ_φ = Δ'_φ + Δ''_φ` (`main.tex` L1365). -/
theorem deltaPhi_eq_add (o : Manifold.Orientation I M (Fin 7)) {k l : ℕ} (hkl : k + l = 7) :
    deltaPhi o hkl = deltaPhiPrime o hkl + deltaPhiDoublePrime o hkl := by
  refine LinearMap.ext fun α ↦ ?_
  cases k with
  | zero =>
      cases l with
      | zero => omega
      | succ l' =>
          dsimp only [deltaPhi, deltaPhiPrime, deltaPhiDoublePrime, LinearMap.add_apply,
            LinearMap.comp_apply, LinearMap.zero_apply]
          rw [SmoothForm.hodgeLaplacian_zero_add_one, add_zero]
  | succ k' =>
      cases l with
      | zero =>
          dsimp only [deltaPhi, deltaPhiPrime, deltaPhiDoublePrime, LinearMap.add_apply,
            LinearMap.comp_apply, LinearMap.zero_apply]
          rw [SmoothForm.hodgeLaplacian_add_one_zero, zero_add]
      | succ l' =>
          dsimp only [deltaPhi, deltaPhiPrime, deltaPhiDoublePrime, LinearMap.add_apply,
            LinearMap.comp_apply]
          exact SmoothForm.hodgeLaplacian_add_one_add_one o hkl (by omega) α

/-- Orthogonality `Δ'_φ ∘ Δ''_φ = 0` (since `d² = 0`). -/
theorem deltaPhiPrime_comp_deltaPhiDoublePrime (o : Manifold.Orientation I M (Fin 7))
    {k l : ℕ} (hkl : k + l = 7) :
    deltaPhiPrime o hkl ∘ₗ deltaPhiDoublePrime o hkl = 0 := by
  cases k with
  | zero => simp [deltaPhiDoublePrime]
  | succ k' =>
      cases l with
      | zero => simp [deltaPhiPrime]
      | succ l' =>
          refine LinearMap.ext fun η ↦ ?_
          dsimp only [deltaPhiPrime, deltaPhiDoublePrime, LinearMap.comp_apply,
            LinearMap.zero_apply]
          have h0 := LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I k')
            (SmoothForm.codifferential o hkl η)
          simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
          rw [h0, map_zero]

/-- Orthogonality `Δ''_φ ∘ Δ'_φ = 0` (since `(d†)² = 0`). -/
theorem deltaPhiDoublePrime_comp_deltaPhiPrime (o : Manifold.Orientation I M (Fin 7))
    {k l : ℕ} (hkl : k + l = 7) :
    deltaPhiDoublePrime o hkl ∘ₗ deltaPhiPrime o hkl = 0 := by
  cases k with
  | zero => simp [deltaPhiDoublePrime]
  | succ k' =>
      cases l with
      | zero => simp [deltaPhiPrime]
      | succ l' =>
          refine LinearMap.ext fun η ↦ ?_
          dsimp only [deltaPhiPrime, deltaPhiDoublePrime, LinearMap.comp_apply,
            LinearMap.zero_apply]
          rw [SmoothForm.codifferential_codifferential, map_zero]

end HodgeLaplacianOperators

section ClosedSmoothFormsDecl

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]

/-- Space `Λ^k_{closed}(M)` of closed smooth `k`-forms (`main.tex` L1366). -/
def closedSmoothForms (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (k : ℕ) :
    Submodule ℝ (SmoothForm I M ℝ k) :=
  LinearMap.ker (mextDerivₗ I k)

end ClosedSmoothFormsDecl

section G2SubspacesWithoutMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Space `Λ^2_{\mathcal{A}_0}(M) = {α ∧ d_M \mathcal{A}_0 : α ∈ Λ^1(M)}` (`main.tex` L1367). -/
def lambdaTwoA0 (A₀ : SmoothForm I M ℝ 0) : Submodule ℝ (SmoothForm I M ℝ 2) :=
  LinearMap.range ((SmoothForm.wedge (k := 1) (l := 1)).flip (mextDerivₗ I 0 A₀))

/-- Space `EΛ^2_{\mathcal{A}_0}(M)` (`main.tex` L1369). -/
def exactLambdaTwoA0 (A₀ : SmoothForm I M ℝ 0) : Submodule ℝ (SmoothForm I M ℝ 2) :=
  LinearMap.range (mextDerivₗ I 1) ⊓ lambdaTwoA0 A₀

/-- Space `Λ^1_{\mathcal{A}_0}(M) = {α ∈ Λ^1(M) : d_M α ∈ Λ^2_{\mathcal{A}_0}(M)}`
(`main.tex` L1370). -/
def lambdaOneA0 (A₀ : SmoothForm I M ℝ 0) : Submodule ℝ (SmoothForm I M ℝ 1) :=
  (lambdaTwoA0 A₀).comap (mextDerivₗ I 1)

/-- Space `Λ^2_φ(M) = {β ∈ Λ^2(M) : β ∧ φ = 0}` (`main.tex` L1372). -/
def lambdaTwoPhi (φ : SmoothForm I M ℝ 3) : Submodule ℝ (SmoothForm I M ℝ 2) :=
  LinearMap.ker ((SmoothForm.wedge (k := 2) (l := 3)).flip φ)

/-- Space `EΛ^2_φ(M)` (`main.tex` L1373). -/
def exactLambdaTwoPhi (φ : SmoothForm I M ℝ 3) : Submodule ℝ (SmoothForm I M ℝ 2) :=
  LinearMap.range (mextDerivₗ I 1) ⊓ lambdaTwoPhi φ

/-- Space `Λ^1_φ(M) = {α ∈ Λ^1(M) : d_M α ∈ Λ^2_φ(M)}` (`main.tex` L1374). -/
def lambdaOnePhi (φ : SmoothForm I M ℝ 3) : Submodule ℝ (SmoothForm I M ℝ 1) :=
  (lambdaTwoPhi φ).comap (mextDerivₗ I 1)

/-- Quotient isomorphism `Λ^1_{\mathcal{A}_0}(M) / Λ^1_{closed}(M) ≃ EΛ^2_{\mathcal{A}_0}(M)`
(`main.tex` L1386). -/
def lambdaOneA0QuotEquivExactLambdaTwoA0 (A₀ : SmoothForm I M ℝ 0) :
    (lambdaOneA0 A₀ ⧸ LinearMap.ker ((mextDerivₗ I 1).domRestrict (lambdaOneA0 A₀))) ≃ₗ[ℝ]
      exactLambdaTwoA0 A₀ :=
  LinearEquiv.ofBijective
    (((LinearMap.ker ((mextDerivₗ I 1).domRestrict (lambdaOneA0 A₀))).liftQ
        ((mextDerivₗ I 1).domRestrict (lambdaOneA0 A₀)) le_rfl).codRestrict
      (exactLambdaTwoA0 A₀) fun q ↦
        Submodule.Quotient.induction_on _ q fun α ↦ ⟨⟨α.1, rfl⟩, α.2⟩)
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro q hq
      refine Submodule.Quotient.induction_on _ q (fun α hα ↦ ?_) hq
      rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
      exact congrArg Subtype.val hα,
    fun ⟨β, ⟨α, hα⟩, hβ⟩ ↦
      ⟨Submodule.Quotient.mk ⟨α, show mextDerivₗ I 1 α ∈ lambdaTwoA0 A₀ from hα ▸ hβ⟩,
        Subtype.ext hα⟩⟩

/-- Quotient isomorphism `Λ^1_φ(M) / Λ^1_{closed}(M) ≃ EΛ^2_φ(M)` (`main.tex` L1386). -/
def lambdaOnePhiQuotEquivExactLambdaTwoPhi (φ : SmoothForm I M ℝ 3) :
    (lambdaOnePhi φ ⧸ LinearMap.ker ((mextDerivₗ I 1).domRestrict (lambdaOnePhi φ))) ≃ₗ[ℝ]
      exactLambdaTwoPhi φ :=
  LinearEquiv.ofBijective
    (((LinearMap.ker ((mextDerivₗ I 1).domRestrict (lambdaOnePhi φ))).liftQ
        ((mextDerivₗ I 1).domRestrict (lambdaOnePhi φ)) le_rfl).codRestrict
      (exactLambdaTwoPhi φ) fun q ↦
        Submodule.Quotient.induction_on _ q fun α ↦ ⟨⟨α.1, rfl⟩, α.2⟩)
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro q hq
      refine Submodule.Quotient.induction_on _ q (fun α hα ↦ ?_) hq
      rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
      exact congrArg Subtype.val hα,
    fun ⟨β, ⟨α, hα⟩, hβ⟩ ↦
      ⟨Submodule.Quotient.mk ⟨α, show mextDerivₗ I 1 α ∈ lambdaTwoPhi φ from hα ▸ hβ⟩,
        Subtype.ext hα⟩⟩

private lemma paperStdG2Form_wedge_one_injective
    (β : EuclideanSpace ℝ (Fin 7) [⋀^Fin 1]→L[ℝ] ℝ)
    (hβ : ContinuousAlternatingMap.wedge β paperStdG2Form = 0) : β = 0 := by
  let flipL : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7) :=
    paperFlip7.toLinearIsometry.toContinuousLinearMap
  have hflip : (β.compContinuousLinearMap flipL).wedge stdG2Form = 0 := by
    have h1 : (β.wedge paperStdG2Form).compContinuousLinearMap flipL = 0 := by
      rw [hβ]; ext v; rfl
    rw [paperStdG2Form_def, ← ContinuousAlternatingMap.wedge_compContinuousLinearMap] at h1
    have hff : stdG2Form.compContinuousLinearMap (flipL.comp flipL) = stdG2Form := by
      ext v
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      congr 1; funext i; exact paperFlip7_comp_self (v i)
    rwa [ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap, hff] at h1
  have hg : g2OneToThree7 (β.compContinuousLinearMap flipL) = 0 := by
    ext v; rw [g2OneToThree7_apply, hflip, map_zero]; rfl
  have hβflip : β.compContinuousLinearMap flipL = 0 :=
    g2OneToThree7.injective (hg.trans (map_zero g2OneToThree7).symm)
  ext v
  have hv := congrFun (congrArg DFunLike.coe hβflip) (fun j ↦ paperFlip7 (v j))
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at hv
  have hcomp : (⇑flipL ∘ fun j : Fin 1 ↦ paperFlip7 (v j)) = v := by
    funext j; exact paperFlip7_comp_self (v j)
  rwa [hcomp] at hv

/-- **Isomorphism `Λ^1(M) ≃ₗ[ℝ] Λ^4_{(2)}(M)` (`main.tex` L1406)**:
on any oriented $7$-manifold `M` equipped with a $G_2$-structure `φ`, exterior multiplication
`α ↦ α ∧ φ` is an `ℝ`-linear isomorphism `SmoothForm I M ℝ 1 ≃ₗ[ℝ] lambdaFour2 φ`. -/
def lambdaOneEquivLambdaFour2 [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (o : Manifold.Orientation I M (Fin 7))
    {φ : SmoothForm I M ℝ 3} (hφ : IsG2Structure o φ) :
    SmoothForm I M ℝ 1 ≃ₗ[ℝ] lambdaFour2 φ :=
  LinearEquiv.ofBijective
    ({ toFun := fun α ↦ ⟨SmoothForm.wedge α φ, (mem_lambdaFour2_iff φ _).2 ⟨α, rfl⟩⟩
       map_add' := fun α₁ α₂ ↦
         Subtype.ext (map_add ((SmoothForm.wedge (k := 1) (l := 3)).flip φ) α₁ α₂)
       map_smul' := fun c α ↦ by
         rw [RingHom.id_apply]
         exact Subtype.ext (map_smul ((SmoothForm.wedge (k := 1) (l := 3)).flip φ) c α) } :
      SmoothForm I M ℝ 1 →ₗ[ℝ] lambdaFour2 φ)
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro α hα
      have hwedge : SmoothForm.wedge α φ = 0 := congrArg Subtype.val hα
      apply Subtype.ext; funext x
      obtain ⟨e, -, hfx⟩ := (isG2Form_def o x (φ.1 x)).mp ((isG2Structure_def o φ).mp hφ x)
      let eSL : EuclideanSpace ℝ (Fin 7) →L[ℝ] TangentSpace I x :=
        e.symm.toLinearIsometry.toContinuousLinearMap
      let β : EuclideanSpace ℝ (Fin 7) [⋀^Fin 1]→L[ℝ] ℝ := (α.1 x).compContinuousLinearMap eSL
      have hβ_wedge : ContinuousAlternatingMap.wedge β paperStdG2Form = 0 := by
        have hcomp_φ : paperStdG2Form = (φ.1 x).compContinuousLinearMap eSL := by
          rw [hfx, compCLM_comp_symm e]
        have hw : (α.1 x).wedge (φ.1 x) = 0 := by
          have h1 := congrFun
            ((SmoothForm.coe_wedge α φ).symm.trans (congrArg Subtype.val hwedge)) x
          simpa [RoughForm.wedge_def, RoughForm.wedgeWith_apply',
            ContinuousAlternatingMap.wedge_def] using h1
        dsimp only [β]
        rw [hcomp_φ, ContinuousAlternatingMap.wedge_compContinuousLinearMap, hw]
        ext u; rfl
      have hβ0 : β = 0 := paperStdG2Form_wedge_one_injective β hβ_wedge
      ext v
      have hv := congrFun (congrArg DFunLike.coe hβ0) (fun j ↦ e (v j))
      simp only [β, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at hv
      have hev : (⇑eSL ∘ fun j : Fin 1 ↦ e (v j)) = v := by
        funext j; exact e.symm_apply_apply (v j)
      rwa [hev] at hv,
    fun ⟨ξ, hξ⟩ ↦ by obtain ⟨α, rfl⟩ := (mem_lambdaFour2_iff φ ξ).1 hξ; exact ⟨α, rfl⟩⟩

end G2SubspacesWithoutMetric

section G2SubspacesWithMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Space `\widetilde{Λ}^2_{\mathcal{A}_0}(M)` (`main.tex` L1368). -/
def lambdaTwoA0Tilde (o : Manifold.Orientation I M (Fin 7)) (A₀ : SmoothForm I M ℝ 0) :
    Submodule ℝ (SmoothForm I M ℝ 2) :=
  lambdaTwoA0 A₀ ⊓ (lambdaTwoA0 A₀).comap (deltaPhiPrime o (k := 2) (l := 5) (by omega))

/-- Space `\widetilde{Λ}^1_{\mathcal{A}_0}(M)` (`main.tex` L1371). -/
def lambdaOneA0Tilde (o : Manifold.Orientation I M (Fin 7)) (A₀ : SmoothForm I M ℝ 0) :
    Submodule ℝ (SmoothForm I M ℝ 1) :=
  lambdaOneA0 A₀ ⊓ (lambdaOneA0 A₀).comap (deltaPhiPrime o (k := 1) (l := 6) (by omega))

end G2SubspacesWithMetric

end Papers.arxiv_2102_05578
end
end
