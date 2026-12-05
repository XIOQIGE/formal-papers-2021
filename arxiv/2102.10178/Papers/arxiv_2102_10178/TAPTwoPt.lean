module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arka Adhikari, Christian Brennecke, Per von
   Soosten, Horng-Tzer Yau, "Dynamical Approach to the TAP Equations for the
   Sherrington–Kirkpatrick Model", arXiv:2102.10178, https://arxiv.org/abs/2102.10178, DOI:
   https://doi.org/10.1007/s10955-021-02773-7. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2102_10178.GaussianSK

import Papers.arxiv_2102_10178.CorrelationDecayTwoPt
import Papers.arxiv_2102_10178.Derivatives
import Papers.arxiv_2102_10178.HierarchicalTwoPtTAP
import Papers.arxiv_2102_10178.PolyBounds
import Papers.arxiv_2102_10178.TAPMag
import Papers.arxiv_2102_10178.TAPTwoPtBounds
import Papers.arxiv_2102_10178.TAPTwoPtTaylor

/-!
# Classical Two-Point and Combined TAP Equations for the SK Model (`cor:main`)

Canonical two-point correlation matrix $M = (m_{kl})_{1 \le k, l \le N}$ and magnetization vector
$m = (m_1, \dots, m_N)$, centered bond-variance fluctuation $L^2$ bounds, and the classical
two-point and combined Thouless–Anderson–Palmer (TAP) equations for the finite-volume
Sherrington–Kirkpatrick (SK) model in the high-temperature regime $0 \le t < \log 2$ under standard
Lean axioms.

## Main declarations

- **Canonical two-point correlation matrix and magnetization vector**:
  `Papers.arxiv_2102_10178.skTwoPtMatrix`, `Papers.arxiv_2102_10178.skTwoPtMatrix_def`,
  `Papers.arxiv_2102_10178.skTwoPtMatrix_apply`, `Papers.arxiv_2102_10178.skMagVec`,
  `Papers.arxiv_2102_10178.skMagVec_def`, `Papers.arxiv_2102_10178.skMagVec_apply`,
  `Papers.arxiv_2102_10178.skTwoPtMatrix_mulVec_skMagVec_apply`.
- **Centered coupling-variance fluctuation bounds**:
  `Papers.arxiv_2102_10178.sum_skScaledMatrix_sq_sub_mean_mul_twoPt_mag_sq_integral_le`,
  `Papers.arxiv_2102_10178.sum_skScaledMatrix_sq_sub_mean_mul_var_twoPt_sq_integral_le`.
- **Classical two-point and combined TAP equations**:
  `Papers.arxiv_2102_10178.sk_tap_twoPt_equation`,
  `Papers.arxiv_2102_10178.sk_tap_twoPt_equation_of_hasLaw`,
  `Papers.arxiv_2102_10178.sk_classical_tap_equations`,
  `Papers.arxiv_2102_10178.sk_classical_tap_equations_of_hasLaw`.

## Source correspondence

In `main.tex` (`arXiv:2102.10178`):
- Section 1 (`cor:main`, `eq:TAP1`, `eq:TAP2`, lines 228–239):
  `skTwoPtMatrix`, `skMagVec`, `sk_tap_twoPt_equation`, `sk_tap_twoPt_equation_of_hasLaw`,
  `sk_classical_tap_equations`, and `sk_classical_tap_equations_of_hasLaw`.
- Section 5 (`eq:TAP2` derivation and centered-variance error bounds, lines 729–736):
  `sum_skScaledMatrix_sq_sub_mean_mul_twoPt_mag_sq_integral_le`,
  `sum_skScaledMatrix_sq_sub_mean_mul_var_twoPt_sq_integral_le`, and `sk_tap_twoPt_equation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_10178

open ProbabilityTheory MeasureTheory Finset
open scoped NNReal

section TwoPointMatrixAndMagnetizationVector

/-- Two-point spin-glass correlation matrix $M = (m_{kl})_{1 \le k, l \le N}$ for unconditioned
Gibbs expectations. -/
noncomputable def skTwoPtMatrix {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ) (τ : Fin N → Bool) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of (skTwoPt g h ∅ ∅ τ)

/-- Definitional unfolding of `Papers.arxiv_2102_10178.skTwoPtMatrix`. -/
theorem skTwoPtMatrix_def {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ) (τ : Fin N → Bool) :
    skTwoPtMatrix g h τ = Matrix.of (skTwoPt g h ∅ ∅ τ) := by rfl

/-- Entrywise evaluation of `skTwoPtMatrix`. -/
@[simp]
theorem skTwoPtMatrix_apply {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ) (τ : Fin N → Bool)
    (k l : Fin N) :
    skTwoPtMatrix g h τ k l = skTwoPt g h ∅ ∅ τ k l := by rfl

/-- Magnetization vector $m = (m_1, \dots, m_N)$ for unconditioned Gibbs expectations. -/
noncomputable def skMagVec {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ) (τ : Fin N → Bool) :
    Fin N → ℝ :=
  skMag g h ∅ ∅ τ

/-- Definitional unfolding of `Papers.arxiv_2102_10178.skMagVec`. -/
theorem skMagVec_def {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ) (τ : Fin N → Bool) :
    skMagVec g h τ = skMag g h ∅ ∅ τ := by rfl

/-- Coordinate evaluation of `skMagVec`. -/
@[simp]
theorem skMagVec_apply {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ) (τ : Fin N → Bool)
    (k : Fin N) :
    skMagVec g h τ k = skMag g h ∅ ∅ τ k := by rfl

/-- Coordinate formula for the matrix-vector product $(M m)_j = \sum_{k=1}^N m_{jk} m_k$. -/
@[simp]
theorem skTwoPtMatrix_mulVec_skMagVec_apply {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    (τ : Fin N → Bool) (j : Fin N) :
    (skTwoPtMatrix g h τ).mulVec (skMagVec g h τ) j =
      ∑ k : Fin N, skTwoPt g h ∅ ∅ τ j k * skMag g h ∅ ∅ τ k := by
  rw [Matrix.mulVec_apply_eq_sum]
  simp

end TwoPointMatrixAndMagnetizationVector

section UniformBondDerivativesAndDoubleIBP

private noncomputable def skBondPartial {N : ℕ} (e : SKBond N)
    (Φ : (Fin N → Fin N → ℝ) → ℝ) : (Fin N → Fin N → ℝ) → ℝ :=
  fun g ↦ fderiv ℝ Φ g (skBasisSym e)

private lemma skBasisSym_apply_eq {N : ℕ} (e : SKBond N) (a b : Fin N) :
    skBasisSym e a b = skBondUpdate (skSymMatrix 0) e.1.1 e.1.2 1 a b := by
  have h := congrArg (fun M : Fin N → Fin N → ℝ ↦ M a b)
    (skBondUpdate_skSymMatrix_eq_add_smul (0 : SKBond N → ℝ) e 1)
  have h0 : skSymMatrix (0 : SKBond N → ℝ) a b = 0 := by
    rw [skSymMatrix_def]; split_ifs <;> rfl
  simp only [Pi.zero_apply, zero_add, Pi.add_apply, one_smul, h0] at h
  exact h.symm

private lemma skBasisSym_skBondOfNe_self {N : ℕ} {i k : Fin N} (hki : k ≠ i) :
    skBasisSym (skBondOfNe hki) i k = 1 := by
  rw [skBasisSym_apply_eq, skBondUpdate_skBondOfNe, skBondUpdate_self_entry]

private lemma skBasisSym_skBondOfNe_other {N : ℕ} {i k l : Fin N} (hki : k ≠ i)
    (hli : l ≠ i) (hlk : l ≠ k) :
    skBasisSym (skBondOfNe hki) i l = 0 := by
  rw [skBasisSym_apply_eq, skBondUpdate_skBondOfNe,
    skBondUpdate_of_ne _ 1 (fun h0 ↦ hlk h0.2) (fun h0 ↦ hli h0.2), skSymMatrix_def]
  split_ifs <;> rfl

private lemma skReducedHam_skBasisSym_empty {N : ℕ} (e : SKBond N) (σ : Fin N → Bool) :
    skReducedHam (skBasisSym e) 0 ∅ ∅ σ = isingSpin (σ e.1.1) * isingSpin (σ e.1.2) := by
  classical
  rw [skReducedHam_def]
  have hlin :
      (∑ i : Fin N,
        if i ∉ (∅ : Finset (Fin N)) ∪ ∅
        then (0 + ∑ j ∈ (∅ : Finset (Fin N)), skBasisSym e i j * isingSpin (σ j)) * isingSpin (σ i)
        else 0) = 0 := by simp
  rw [hlin, add_zero]
  have hterm (a b : Fin N) :
      (if a < b ∧ a ∉ (∅ : Finset (Fin N)) ∪ ∅ ∧ b ∉ (∅ : Finset (Fin N)) ∪ ∅
       then skBasisSym e a b * isingSpin (σ a) * isingSpin (σ b) else 0) =
      if a = e.1.1 ∧ b = e.1.2 then isingSpin (σ e.1.1) * isingSpin (σ e.1.2) else 0 := by
    simp only [union_empty, notMem_empty, not_false_eq_true, and_self, and_true,
      skBasisSym_apply_eq, skBondUpdate_def]
    by_cases hab : a < b
    · have hnot : ¬(a = e.1.2 ∧ b = e.1.1) := by
        rintro ⟨rfl, rfl⟩; exact hab.asymm e.2
      by_cases heq : a = e.1.1 ∧ b = e.1.2
      · rcases heq with ⟨rfl, rfl⟩; simp [hab]
      · simp [hab, heq, hnot]
    · have hnot1 : ¬(a = e.1.1 ∧ b = e.1.2) := by
        rintro ⟨rfl, rfl⟩; exact hab e.2
      simp [hab, hnot1]
  simp_rw [hterm]
  rw [Finset.sum_eq_single e.1.1]
  · rw [Finset.sum_eq_single e.1.2]
    · simp
    · intro b _ hb; simp [hb]
    · intro hm; exact absurd (mem_univ _) hm
  · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
  · intro hm; exact absurd (mem_univ _) hm

private lemma skBondPartial_const {N : ℕ} (e : SKBond N) (c : ℝ) :
    skBondPartial e (fun _ : Fin N → Fin N → ℝ ↦ c) = fun _ ↦ 0 := by
  ext g; dsimp [skBondPartial]; rw [(hasFDerivAt_const c g).fderiv]; rfl

private lemma skBondPartial_add {N : ℕ} (e : SKBond N) {Φ₁ Φ₂ : (Fin N → Fin N → ℝ) → ℝ}
    (h₁ : PolyDerivBounded Φ₁) (h₂ : PolyDerivBounded Φ₂) :
    skBondPartial e (fun g ↦ Φ₁ g + Φ₂ g) =
      fun g ↦ skBondPartial e Φ₁ g + skBondPartial e Φ₂ g := by
  ext g; dsimp [skBondPartial]
  have hd := ((h₁.1.differentiable two_ne_zero g).hasFDerivAt.add
    (h₂.1.differentiable two_ne_zero g).hasFDerivAt).fderiv
  change fderiv ℝ (Φ₁ + Φ₂) g (skBasisSym e) = _
  rw [hd]; rfl

private lemma skBondPartial_sub {N : ℕ} (e : SKBond N) {Φ₁ Φ₂ : (Fin N → Fin N → ℝ) → ℝ}
    (h₁ : PolyDerivBounded Φ₁) (h₂ : PolyDerivBounded Φ₂) :
    skBondPartial e (fun g ↦ Φ₁ g - Φ₂ g) =
      fun g ↦ skBondPartial e Φ₁ g - skBondPartial e Φ₂ g := by
  ext g; dsimp [skBondPartial]
  have hd := ((h₁.1.differentiable two_ne_zero g).hasFDerivAt.sub
    (h₂.1.differentiable two_ne_zero g).hasFDerivAt).fderiv
  change fderiv ℝ (Φ₁ - Φ₂) g (skBasisSym e) = _
  rw [hd]; rfl

private lemma skBondPartial_mul {N : ℕ} (e : SKBond N) {Φ₁ Φ₂ : (Fin N → Fin N → ℝ) → ℝ}
    (h₁ : PolyDerivBounded Φ₁) (h₂ : PolyDerivBounded Φ₂) :
    skBondPartial e (fun g ↦ Φ₁ g * Φ₂ g) =
      fun g ↦ Φ₁ g * skBondPartial e Φ₂ g + skBondPartial e Φ₁ g * Φ₂ g := by
  ext g; dsimp [skBondPartial]
  have hd := ((h₁.1.differentiable two_ne_zero g).hasFDerivAt.mul
    (h₂.1.differentiable two_ne_zero g).hasFDerivAt).fderiv
  change fderiv ℝ (Φ₁ * Φ₂) g (skBasisSym e) = _
  rw [hd]; simp [mul_comm]

private lemma skBondPartial_entry {N : ℕ} (e : SKBond N) (a b : Fin N) :
    skBondPartial e (fun g : Fin N → Fin N → ℝ ↦ g a b) = fun _ ↦ skBasisSym e a b := by
  ext g; dsimp [skBondPartial]
  let L : (Fin N → Fin N → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) b).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin N → ℝ) a)
  change fderiv ℝ L g (skBasisSym e) = _
  rw [L.fderiv]; rfl

private lemma skBondPartial_skExpect {N : ℕ} (e : SKBond N) (h : ℝ) (τ : Fin N → Bool)
    (f : (Fin N → Bool) → ℝ) :
    skBondPartial e (fun g ↦ skExpect g h ∅ ∅ τ f) = fun g ↦
      skExpect g h ∅ ∅ τ (fun σ ↦ f σ * (isingSpin (σ e.1.1) * isingSpin (σ e.1.2))) -
        skExpect g h ∅ ∅ τ f *
          skExpect g h ∅ ∅ τ (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2)) := by
  ext g; dsimp [skBondPartial]
  have hcd : ContDiff ℝ 2 (fun g' : Fin N → Fin N → ℝ ↦ skExpect g' h ∅ ∅ τ f) :=
    contDiff_skExpect h ∅ ∅ τ f
  have hline : HasDerivAt (fun s : ℝ ↦ g + s • skBasisSym e) (skBasisSym e) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (skBasisSym e)).const_add g
  have hfd : HasFDerivAt (fun g' ↦ skExpect g' h ∅ ∅ τ f)
      (fderiv ℝ (fun g' ↦ skExpect g' h ∅ ∅ τ f) (g + (0 : ℝ) • skBasisSym e))
      (g + (0 : ℝ) • skBasisSym e) :=
    (hcd.differentiable two_ne_zero (g + (0 : ℝ) • skBasisSym e)).hasFDerivAt
  have hd1 := hfd.comp_hasDerivAt (0 : ℝ) hline
  have hd2 := hasDerivAt_skExpect_line g (skBasisSym e) h ∅ ∅ τ f 0
  have heq := hd1.unique hd2
  simp only [zero_smul, add_zero] at heq
  rw [heq]; simp_rw [skReducedHam_skBasisSym_empty]

private def HasUniformBondDerivs {N : ℕ} :
    ℕ → ℝ → ((Fin N → Fin N → ℝ) → ℝ) → Prop
  | 0, M, Φ => PolyDerivBounded Φ ∧ 0 ≤ M ∧ ∀ g, |Φ g| ≤ M
  | n + 1, M, Φ =>
      PolyDerivBounded Φ ∧ 0 ≤ M ∧ (∀ g, |Φ g| ≤ M) ∧
        ∀ e : SKBond N, HasUniformBondDerivs n M (skBondPartial e Φ)

private lemma HasUniformBondDerivs.pdb {N : ℕ} {n : ℕ} {M : ℝ}
    {Φ : (Fin N → Fin N → ℝ) → ℝ} (h : HasUniformBondDerivs n M Φ) :
    PolyDerivBounded Φ := by
  cases n <;> exact h.1

private lemma HasUniformBondDerivs.nonneg {N : ℕ} {n : ℕ} {M : ℝ}
    {Φ : (Fin N → Fin N → ℝ) → ℝ} (h : HasUniformBondDerivs n M Φ) :
    0 ≤ M := by
  cases n <;> exact h.2.1

private lemma HasUniformBondDerivs.bound {N : ℕ} {n : ℕ} {M : ℝ}
    {Φ : (Fin N → Fin N → ℝ) → ℝ} (h : HasUniformBondDerivs n M Φ)
    (g : Fin N → Fin N → ℝ) : |Φ g| ≤ M := by
  cases n with
  | zero => exact h.2.2 g
  | succ _ => exact h.2.2.1 g

private lemma HasUniformBondDerivs.mono {N : ℕ} {n : ℕ} {M M' : ℝ}
    {Φ : (Fin N → Fin N → ℝ) → ℝ} (h : HasUniformBondDerivs n M Φ) (hle : M ≤ M') :
    HasUniformBondDerivs n M' Φ := by
  induction n generalizing Φ with
  | zero =>
    exact ⟨h.1, h.2.1.trans hle, fun g ↦ (h.2.2 g).trans hle⟩
  | succ k ih =>
    exact ⟨h.1, h.2.1.trans hle, fun g ↦ (h.2.2.1 g).trans hle,
      fun e ↦ ih (h.2.2.2 e)⟩

private lemma HasUniformBondDerivs.of_succ {N : ℕ} {n : ℕ} {M : ℝ}
    {Φ : (Fin N → Fin N → ℝ) → ℝ} (h : HasUniformBondDerivs (n + 1) M Φ) :
    HasUniformBondDerivs n M Φ := by
  induction n generalizing Φ with
  | zero => exact ⟨h.1, h.2.1, h.2.2.1⟩
  | succ k ih => exact ⟨h.1, h.2.1, h.2.2.1, fun e ↦ ih (h.2.2.2 e)⟩

private lemma hasUniformBondDerivs_const {N : ℕ} (n : ℕ) (c : ℝ) :
    HasUniformBondDerivs (N := N) n |c| (fun _ ↦ c) := by
  induction n generalizing c with
  | zero => exact ⟨polyDerivBounded_const c, abs_nonneg c, fun _ ↦ le_rfl⟩
  | succ k ih =>
    refine ⟨polyDerivBounded_const c, abs_nonneg c, fun _ ↦ le_rfl, fun e ↦ ?_⟩
    rw [skBondPartial_const]
    exact (ih 0).mono (by simp [abs_nonneg c])

private lemma HasUniformBondDerivs.add {N : ℕ} {n : ℕ} {M₁ M₂ : ℝ}
    {Φ₁ Φ₂ : (Fin N → Fin N → ℝ) → ℝ}
    (h₁ : HasUniformBondDerivs n M₁ Φ₁) (h₂ : HasUniformBondDerivs n M₂ Φ₂) :
    HasUniformBondDerivs n (M₁ + M₂) (fun g ↦ Φ₁ g + Φ₂ g) := by
  induction n generalizing Φ₁ Φ₂ with
  | zero =>
    exact ⟨h₁.1.add h₂.1, add_nonneg h₁.2.1 h₂.2.1,
      fun g ↦ (abs_add_le _ _).trans (add_le_add (h₁.2.2 g) (h₂.2.2 g))⟩
  | succ k ih =>
    refine ⟨h₁.1.add h₂.1, add_nonneg h₁.2.1 h₂.2.1,
      fun g ↦ (abs_add_le _ _).trans (add_le_add (h₁.2.2.1 g) (h₂.2.2.1 g)), fun e ↦ ?_⟩
    rw [skBondPartial_add e h₁.1 h₂.1]
    exact ih (h₁.2.2.2 e) (h₂.2.2.2 e)

private lemma HasUniformBondDerivs.sub {N : ℕ} {n : ℕ} {M₁ M₂ : ℝ}
    {Φ₁ Φ₂ : (Fin N → Fin N → ℝ) → ℝ}
    (h₁ : HasUniformBondDerivs n M₁ Φ₁) (h₂ : HasUniformBondDerivs n M₂ Φ₂) :
    HasUniformBondDerivs n (M₁ + M₂) (fun g ↦ Φ₁ g - Φ₂ g) := by
  induction n generalizing Φ₁ Φ₂ with
  | zero =>
    exact ⟨h₁.1.sub h₂.1, add_nonneg h₁.2.1 h₂.2.1,
      fun g ↦ (abs_sub _ _).trans (add_le_add (h₁.2.2 g) (h₂.2.2 g))⟩
  | succ k ih =>
    refine ⟨h₁.1.sub h₂.1, add_nonneg h₁.2.1 h₂.2.1,
      fun g ↦ (abs_sub _ _).trans (add_le_add (h₁.2.2.1 g) (h₂.2.2.1 g)), fun e ↦ ?_⟩
    rw [skBondPartial_sub e h₁.1 h₂.1]
    exact ih (h₁.2.2.2 e) (h₂.2.2.2 e)

private lemma HasUniformBondDerivs.mul {N : ℕ} {n : ℕ} {M₁ M₂ : ℝ}
    {Φ₁ Φ₂ : (Fin N → Fin N → ℝ) → ℝ}
    (h₁ : HasUniformBondDerivs n M₁ Φ₁) (h₂ : HasUniformBondDerivs n M₂ Φ₂) :
    HasUniformBondDerivs n ((2 : ℝ) ^ n * M₁ * M₂) (fun g ↦ Φ₁ g * Φ₂ g) := by
  induction n generalizing Φ₁ Φ₂ with
  | zero =>
    have hm1 := h₁.2.1; have hm2 := h₂.2.1
    refine ⟨h₁.1.mul h₂.1, by positivity, fun g ↦ ?_⟩
    rw [pow_zero, one_mul, abs_mul]
    exact mul_le_mul (h₁.2.2 g) (h₂.2.2 g) (abs_nonneg _) hm1
  | succ k ih =>
    have hm1 := h₁.2.1; have hm2 := h₂.2.1
    have h1p : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    refine ⟨h₁.1.mul h₂.1, by positivity, fun g ↦ ?_, fun e ↦ ?_⟩
    · rw [abs_mul]
      calc |Φ₁ g| * |Φ₂ g| ≤ M₁ * M₂ :=
            mul_le_mul (h₁.2.2.1 g) (h₂.2.2.1 g) (abs_nonneg _) hm1
        _ = 1 * M₁ * M₂ := by ring
        _ ≤ (2 : ℝ) ^ (k + 1) * M₁ * M₂ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1p hm1) hm2
    · rw [skBondPartial_mul e h₁.1 h₂.1]
      have hp1 := ih h₁.of_succ (h₂.2.2.2 e)
      have hp2 := ih (h₁.2.2.2 e) h₂.of_succ
      exact (hp1.add hp2).mono (by rw [pow_succ]; linarith)

private def skExpectDerivBound : ℕ → ℝ
  | 0 => 1
  | n + 1 => 1 + skExpectDerivBound n + (2 : ℝ) ^ n * skExpectDerivBound n * skExpectDerivBound n

private lemma skExpectDerivBound_nonneg (n : ℕ) : 0 ≤ skExpectDerivBound n := by
  induction n with
  | zero => norm_num [skExpectDerivBound]
  | succ k ih =>
    dsimp [skExpectDerivBound]
    positivity

private lemma one_le_skExpectDerivBound (n : ℕ) : 1 ≤ skExpectDerivBound n := by
  cases n with
  | zero => norm_num [skExpectDerivBound]
  | succ k =>
    have h0 := skExpectDerivBound_nonneg k
    dsimp [skExpectDerivBound]
    have hprod : 0 ≤ (2 : ℝ) ^ k * skExpectDerivBound k * skExpectDerivBound k := by positivity
    linarith

private lemma hasUniformBondDerivs_skExpect {N : ℕ} (n : ℕ) (h : ℝ) (τ : Fin N → Bool)
    {f : (Fin N → Bool) → ℝ} (hf : ∀ σ, |f σ| ≤ 1) :
    HasUniformBondDerivs n (skExpectDerivBound n) (fun g ↦ skExpect g h ∅ ∅ τ f) := by
  induction n generalizing f with
  | zero =>
    exact ⟨polyDerivBounded_skExpect h ∅ ∅ τ f, zero_le_one,
      fun g ↦ abs_skExpect_le g h ∅ ∅ τ fun σ _ ↦ hf σ⟩
  | succ k ih =>
    refine ⟨polyDerivBounded_skExpect h ∅ ∅ τ f, skExpectDerivBound_nonneg (k + 1),
      fun g ↦ (abs_skExpect_le g h ∅ ∅ τ fun σ _ ↦ hf σ).trans (one_le_skExpectDerivBound (k + 1)),
      fun e ↦ ?_⟩
    rw [skBondPartial_skExpect]
    have hf1 : ∀ σ : Fin N → Bool,
        |f σ * (isingSpin (σ e.1.1) * isingSpin (σ e.1.2))| ≤ 1 := fun σ ↦ by
      rw [abs_mul, abs_mul, abs_isingSpin, abs_isingSpin, mul_one, mul_one]
      exact hf σ
    have hf2 : ∀ σ : Fin N → Bool,
        |isingSpin (σ e.1.1) * isingSpin (σ e.1.2)| ≤ 1 := fun σ ↦ by
      rw [abs_mul, abs_isingSpin, abs_isingSpin, mul_one]
    have hA := ih hf1
    have hB := (ih hf).mul (ih hf2)
    refine (hA.sub hB).mono ?_
    dsimp [skExpectDerivBound]
    linarith

private lemma hasUniformBondDerivs_skMag {N : ℕ} (n : ℕ) (h : ℝ) (τ : Fin N → Bool)
    (a : Fin N) :
    HasUniformBondDerivs n (skExpectDerivBound n) (fun g ↦ skMag g h ∅ ∅ τ a) := by
  simp_rw [funext fun g ↦ skMag_def g h ∅ ∅ τ a]
  exact hasUniformBondDerivs_skExpect n h τ fun σ ↦ (abs_isingSpin (σ a)).le

private def skTwoPtDerivBound (n : ℕ) : ℝ :=
  skExpectDerivBound n + (2 : ℝ) ^ n * skExpectDerivBound n * skExpectDerivBound n

private lemma hasUniformBondDerivs_skTwoPt {N : ℕ} (n : ℕ) (h : ℝ) (τ : Fin N → Bool)
    (a b : Fin N) :
    HasUniformBondDerivs n (skTwoPtDerivBound n) (fun g ↦ skTwoPt g h ∅ ∅ τ a b) := by
  simp_rw [funext fun g ↦ skTwoPt_def g h ∅ ∅ τ a b]
  have h1 := hasUniformBondDerivs_skExpect n h τ
    (f := fun σ ↦ isingSpin (σ a) * isingSpin (σ b)) fun σ ↦ by
      rw [abs_mul, abs_isingSpin, abs_isingSpin, mul_one]
  exact h1.sub ((hasUniformBondDerivs_skMag n h τ a).mul (hasUniformBondDerivs_skMag n h τ b))

private lemma deriv_skBondUpdate_eq_skBondPartial {N : ℕ} {s : SKBond N → ℝ}
    {i k : Fin N} (hik : k ≠ i) {F : (Fin N → Fin N → ℝ) → ℝ}
    (hF : PolyDerivBounded F) (w : SKBond N → ℝ) :
    deriv (fun y ↦ F (skBondUpdate (skScaledMatrix s w) i k y)) (skScaledMatrix s w i k) =
      skBondPartial (skBondOfNe hik) F (skScaledMatrix s w) := by
  let e : SKBond N := skBondOfNe hik
  let g := skScaledMatrix s w
  let u : SKBond N → ℝ := fun e' ↦ √(s e' / N) * w e'
  have hg_eq : g = skSymMatrix u := rfl
  have hline (y : ℝ) : skBondUpdate g i k y = (g - g i k • skBasisSym e) + y • skBasisSym e := by
    have h1 := skBondUpdate_skSymMatrix_eq_add_smul u e (y - u e)
    rw [← hg_eq, skBondUpdate_skBondOfNe, ← skSymMatrix_skBondOfNe u hik, ← hg_eq] at h1
    have hadd : g i k + (y - g i k) = y := by ring
    rw [hadd] at h1
    rw [h1, sub_smul]
    abel
  have hline_d : HasDerivAt (fun y : ℝ ↦ skBondUpdate g i k y) (skBasisSym e) (g i k) := by
    simp_rw [hline]
    simpa using ((hasDerivAt_id (g i k)).smul_const (skBasisSym e)).const_add
      (g - g i k • skBasisSym e)
  have hfd : HasFDerivAt F (fderiv ℝ F (skBondUpdate g i k (g i k)))
      (skBondUpdate g i k (g i k)) :=
    (hF.1.differentiable two_ne_zero (skBondUpdate g i k (g i k))).hasFDerivAt
  have hd := (hfd.comp_hasDerivAt (g i k) hline_d).deriv
  rwa [skBondUpdate_apply_self (skScaledMatrix_symm s w) i k] at hd

private lemma integral_skScaledMatrix_entry_mul_eq_skBondPartial {N : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {i k : Fin N} (hik : k ≠ i) {F : (Fin N → Fin N → ℝ) → ℝ} (hF : PolyDerivBounded F) :
    ∫ w, skScaledMatrix (fun _ ↦ t) w i k * F (skScaledMatrix (fun _ ↦ t) w) ∂skStdMeasure N =
      (t / N) * ∫ w, skBondPartial (skBondOfNe hik) F (skScaledMatrix (fun _ ↦ t) w)
        ∂skStdMeasure N := by
  have hibp := integral_skScaledMatrix_entry_mul_of_polyDerivBounded
    (s := fun _ : SKBond N ↦ t) (fun _ ↦ ht) hik hF
  rw [hibp, skSymMatrix_skBondOfNe _ hik]
  simp_rw [deriv_skBondUpdate_eq_skBondPartial hik hF]

private lemma integral_skScaledMatrix_sq_sub_mean_mul {N : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {i k : Fin N} (hik : k ≠ i) {H : (Fin N → Fin N → ℝ) → ℝ}
    (hH0 : PolyDerivBounded H) (hH1 : PolyDerivBounded (skBondPartial (skBondOfNe hik) H)) :
    ∫ w, ((skScaledMatrix (fun _ ↦ t) w i k) ^ 2 - t / N) *
        H (skScaledMatrix (fun _ ↦ t) w) ∂skStdMeasure N =
      (t / N) ^ 2 * ∫ w, skBondPartial (skBondOfNe hik)
        (skBondPartial (skBondOfNe hik) H) (skScaledMatrix (fun _ ↦ t) w) ∂skStdMeasure N := by
  let s : SKBond N → ℝ := fun _ ↦ t
  let e : SKBond N := skBondOfNe hik
  have h1_pdb : PolyDerivBounded (fun g ↦ g i k * H g) :=
    (polyDerivBounded_entry i k).mul hH0
  have h2_int : Integrable (fun w ↦ skScaledMatrix s w i k *
      (skScaledMatrix s w i k * H (skScaledMatrix s w))) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s ((polyDerivBounded_entry i k).mul h1_pdb)
  have h0_int : Integrable (fun w ↦ H (skScaledMatrix s w)) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s hH0
  have hsplit : (fun w ↦ ((skScaledMatrix s w i k) ^ 2 - t / N) * H (skScaledMatrix s w)) =
      fun w ↦ skScaledMatrix s w i k * (skScaledMatrix s w i k * H (skScaledMatrix s w)) -
        (t / N) * H (skScaledMatrix s w) := funext fun _ ↦ by ring
  rw [hsplit, integral_sub h2_int (h0_int.const_mul (t / N)), integral_const_mul,
    integral_skScaledMatrix_entry_mul_eq_skBondPartial ht hik h1_pdb]
  have hp_eq : skBondPartial (skBondOfNe hik) (fun g ↦ g i k * H g) =
      fun g ↦ H g + g i k * skBondPartial e H g := by
    rw [skBondPartial_mul (skBondOfNe hik) (polyDerivBounded_entry i k) hH0,
      skBondPartial_entry (skBondOfNe hik) i k]
    ext g; rw [skBasisSym_skBondOfNe_self hik]; ring
  simp_rw [hp_eq]
  have hd_int : Integrable (fun w ↦ skScaledMatrix s w i k *
      skBondPartial e H (skScaledMatrix s w)) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s ((polyDerivBounded_entry i k).mul hH1)
  rw [integral_add h0_int hd_int, mul_add, add_sub_cancel_left,
    integral_skScaledMatrix_entry_mul_eq_skBondPartial ht hik hH1, ← mul_assoc, ← sq]

private lemma skBondPartial_sq_sub_const_other {N : ℕ} {i k l : Fin N}
    (hki : k ≠ i) (hli : l ≠ i) (hlk : l ≠ k) (c : ℝ)
    {G : (Fin N → Fin N → ℝ) → ℝ} (hG : PolyDerivBounded G) :
    skBondPartial (skBondOfNe hki) (fun g ↦ ((g i l) ^ 2 - c) * G g) =
      fun g ↦ ((g i l) ^ 2 - c) * skBondPartial (skBondOfNe hki) G g := by
  let ek := skBondOfNe hki
  have hQ_pdb : PolyDerivBounded (fun g : Fin N → Fin N → ℝ ↦ (g i l) ^ 2 - c) :=
    (polyDerivBounded_entry i l).sq.sub (polyDerivBounded_const c)
  have hQ_zero : skBondPartial ek (fun g : Fin N → Fin N → ℝ ↦ (g i l) ^ 2 - c) = fun _ ↦ 0 := by
    have hsq_eq : (fun g : Fin N → Fin N → ℝ ↦ (g i l) ^ 2) = fun g ↦ g i l * g i l :=
      funext fun g ↦ pow_two (g i l)
    rw [skBondPartial_sub ek (polyDerivBounded_entry i l).sq (polyDerivBounded_const c),
      skBondPartial_const, hsq_eq,
      skBondPartial_mul ek (polyDerivBounded_entry i l) (polyDerivBounded_entry i l),
      skBondPartial_entry]
    ext g; rw [skBasisSym_skBondOfNe_other hki hli hlk]; ring
  rw [skBondPartial_mul ek hQ_pdb hG, hQ_zero]
  ext g; ring

private lemma integral_offdiag_sq_sub_mean_mul_le {N : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {i k l : Fin N} (hki : k ≠ i) (hli : l ≠ i) (hlk : l ≠ k)
    {M : ℝ} {G : (Fin N → Fin N → ℝ) → ℝ} (hG : HasUniformBondDerivs 4 M G) :
    ∫ w, ((skScaledMatrix (fun _ ↦ t) w i k) ^ 2 - t / N) *
        (((skScaledMatrix (fun _ ↦ t) w i l) ^ 2 - t / N) *
          G (skScaledMatrix (fun _ ↦ t) w)) ∂skStdMeasure N ≤
      M * (t / N) ^ 4 := by
  let ek := skBondOfNe hki
  let el := skBondOfNe hli
  let G₁ := skBondPartial ek G
  let G₂ := skBondPartial ek G₁
  let G₃ := skBondPartial el G₂
  let G₄ := skBondPartial el G₃
  have hG1 : HasUniformBondDerivs 3 M G₁ := hG.2.2.2 ek
  have hG2 : HasUniformBondDerivs 2 M G₂ := hG1.2.2.2 ek
  have hG3 : HasUniformBondDerivs 1 M G₃ := hG2.2.2.2 el
  have hG4 : HasUniformBondDerivs 0 M G₄ := hG3.2.2.2 el
  have hQ_pdb : PolyDerivBounded (fun g : Fin N → Fin N → ℝ ↦ (g i l) ^ 2 - t / N) :=
    (polyDerivBounded_entry i l).sq.sub (polyDerivBounded_const (t / N))
  have hp1 : skBondPartial ek (fun g ↦ ((g i l) ^ 2 - t / N) * G g) =
      fun g ↦ ((g i l) ^ 2 - t / N) * G₁ g :=
    skBondPartial_sq_sub_const_other hki hli hlk (t / N) hG.pdb
  have hp2 : skBondPartial ek (skBondPartial ek (fun g ↦ ((g i l) ^ 2 - t / N) * G g)) =
      fun g ↦ ((g i l) ^ 2 - t / N) * G₂ g := by
    rw [hp1]
    exact skBondPartial_sq_sub_const_other hki hli hlk (t / N) hG1.pdb
  have hibp_k := integral_skScaledMatrix_sq_sub_mean_mul ht hki (hQ_pdb.mul hG.pdb)
    (hp1.symm ▸ (hQ_pdb.mul hG1.pdb))
  rw [hp2] at hibp_k
  have hibp_l := integral_skScaledMatrix_sq_sub_mean_mul ht hli hG2.pdb hG3.pdb
  rw [hibp_k, hibp_l]
  have hG4_int : Integrable (fun w ↦ G₄ (skScaledMatrix (fun _ ↦ t) w)) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded _ hG4.pdb
  have hG4_le : ∫ w, G₄ (skScaledMatrix (fun _ ↦ t) w) ∂skStdMeasure N ≤ M := by
    have hm := integral_mono hG4_int (integrable_const M) fun w ↦
      (le_abs_self _).trans (hG4.bound _)
    simpa [measureReal_def] using hm
  calc (t / N) ^ 2 * ((t / N) ^ 2 * ∫ w, G₄ (skScaledMatrix (fun _ ↦ t) w) ∂skStdMeasure N)
      ≤ (t / N) ^ 2 * ((t / N) ^ 2 * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG4_le (sq_nonneg _)) (sq_nonneg _)
    _ = M * (t / N) ^ 4 := by ring

private lemma sq_sub_mean_sq_integral_le {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2)
    {i k : Fin N} (hki : k ≠ i) :
    ∫ w, ((skScaledMatrix (fun _ ↦ t) w i k) ^ 2 - t / N) ^ 2 ∂skStdMeasure N ≤
      (8 * (Real.log 2) ^ 2) / (N : ℝ) ^ 2 := by
  let s : SKBond N → ℝ := fun _ ↦ t
  have hg4_int : Integrable (fun w ↦ (skScaledMatrix s w i k) ^ 4) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s ((polyDerivBounded_entry i k).pow 4)
  have h_lhs_int : Integrable (fun w ↦ ((skScaledMatrix s w i k) ^ 2 - t / N) ^ 2)
      (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s
      (((polyDerivBounded_entry i k).sq.sub (polyDerivBounded_const (t / N))).sq)
  have him := integral_mono h_lhs_int
    ((hg4_int.const_mul 2).fun_add (integrable_const (2 * (t / N) ^ 2))) fun w ↦ by
      nlinarith [sq_nonneg ((skScaledMatrix s w i k) ^ 2 + t / N)]
  rw [integral_add (hg4_int.const_mul 2) (integrable_const _), integral_const_mul] at him
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at him
  have hg4_eq : ∫ w, (skScaledMatrix s w i k) ^ 4 ∂skStdMeasure N = 3 * (t / N) ^ 2 := by
    have h0 := skScaledMatrix_entry_pow_integral ht0 hki 2
    have hdf : (Nat.doubleFactorial (2 * 2 - 1) : ℝ) = 3 := by norm_num [Nat.doubleFactorial]
    simpa [s, hdf, mul_comm] using h0
  rw [hg4_eq] at him
  have ht2 : t ^ 2 ≤ (Real.log 2) ^ 2 := pow_le_pow_left₀ ht0 ht1.le 2
  calc ∫ w, ((skScaledMatrix s w i k) ^ 2 - t / N) ^ 2 ∂skStdMeasure N
      ≤ 2 * (3 * (t / N) ^ 2) + 2 * (t / N) ^ 2 := him
    _ = 8 * t ^ 2 / (N : ℝ) ^ 2 := by ring
    _ ≤ (8 * (Real.log 2) ^ 2) / (N : ℝ) ^ 2 := by gcongr

private lemma sq_sub_mean_pow_four_integral_le {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < Real.log 2) {i k : Fin N} (hki : k ≠ i) :
    ∫ w, ((skScaledMatrix (fun _ ↦ t) w i k) ^ 2 - t / N) ^ 4 ∂skStdMeasure N ≤
      (848 * (Real.log 2) ^ 4 + 1) / (N : ℝ) ^ 4 := by
  let s : SKBond N → ℝ := fun _ ↦ t
  have hg8_int : Integrable (fun w ↦ (skScaledMatrix s w i k) ^ 8) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s ((polyDerivBounded_entry i k).pow 8)
  have h_lhs_int : Integrable (fun w ↦ ((skScaledMatrix s w i k) ^ 2 - t / N) ^ 4)
      (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s
      (((polyDerivBounded_entry i k).sq.sub (polyDerivBounded_const (t / N))).pow 4)
  have him := integral_mono h_lhs_int
    ((hg8_int.const_mul 8).fun_add (integrable_const (8 * (t / N) ^ 4))) fun w ↦ by
      let a := (skScaledMatrix s w i k) ^ 2
      let b := t / (N : ℝ)
      have h1 : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
      have h2 := pow_le_pow_left₀ (sq_nonneg (a - b)) h1 2
      have h3 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by
        nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
      calc (a - b) ^ 4 = ((a - b) ^ 2) ^ 2 := by ring
        _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := h2
        _ = 4 * (a ^ 2 + b ^ 2) ^ 2 := by ring
        _ ≤ 4 * (2 * (a ^ 4 + b ^ 4)) := mul_le_mul_of_nonneg_left h3 (by norm_num)
        _ = 8 * (skScaledMatrix s w i k) ^ 8 + 8 * (t / N) ^ 4 := by dsimp [a, b]; ring
  rw [integral_add (hg8_int.const_mul 8) (integrable_const _), integral_const_mul] at him
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at him
  have hg8_eq : ∫ w, (skScaledMatrix s w i k) ^ 8 ∂skStdMeasure N = 105 * (t / N) ^ 4 := by
    have h0 := skScaledMatrix_entry_pow_integral ht0 hki 4
    have hdf : (Nat.doubleFactorial (2 * 4 - 1) : ℝ) = 105 := by norm_num [Nat.doubleFactorial]
    simpa [s, hdf, mul_comm] using h0
  rw [hg8_eq] at him
  have ht4 : t ^ 4 ≤ (Real.log 2) ^ 4 := pow_le_pow_left₀ ht0 ht1.le 4
  calc ∫ w, ((skScaledMatrix s w i k) ^ 2 - t / N) ^ 4 ∂skStdMeasure N
      ≤ 8 * (105 * (t / N) ^ 4) + 8 * (t / N) ^ 4 := him
    _ = (848 * t ^ 4) / (N : ℝ) ^ 4 := by ring
    _ ≤ (848 * (Real.log 2) ^ 4 + 1) / (N : ℝ) ^ 4 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        linarith [mul_le_mul_of_nonneg_left ht4 (by norm_num : (0 : ℝ) ≤ 848)]

private lemma sq_sub_mean_sq_mul_skTwoPt_sq_integral_le {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < Real.log 2) (h : ℝ) (τ : Fin N → Bool) {i k a b : Fin N}
    (hki : k ≠ i) {C₄ : ℝ} (hC₄ : 0 < C₄)
    (hbd₄ : ∫ w, (skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ a b) ^ 4 ∂skStdMeasure N ≤
      C₄ / (N : ℝ))
    (hNpos : (0 : ℝ) < N) :
    ∫ w, ((skScaledMatrix (fun _ ↦ t) w i k) ^ 2 - t / N) ^ 2 *
        (skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ a b) ^ 2 ∂skStdMeasure N ≤
      √((848 * (Real.log 2) ^ 4 + 1) * C₄) / (N : ℝ) ^ (5 / 2 : ℝ) := by
  let s : SKBond N → ℝ := fun _ ↦ t
  let C_g : ℝ := 848 * (Real.log 2) ^ 4 + 1
  have hCg_pos : 0 < C_g := by dsimp [C_g]; positivity
  have hQ_pdb : PolyDerivBounded (fun g : Fin N → Fin N → ℝ ↦ ((g i k) ^ 2 - t / N) ^ 2) :=
    ((polyDerivBounded_entry i k).sq.sub (polyDerivBounded_const (t / N))).sq
  have hM_pdb : PolyDerivBounded (fun g : Fin N → Fin N → ℝ ↦ (skTwoPt g h ∅ ∅ τ a b) ^ 2) :=
    (polyDerivBounded_skTwoPt h ∅ ∅ τ a b).sq
  have hf2 : Integrable (fun w ↦ (((skScaledMatrix s w i k) ^ 2 - t / N) ^ 2) ^ 2)
      (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s hQ_pdb.sq
  have hg2 : Integrable (fun w ↦ ((skTwoPt (skScaledMatrix s w) h ∅ ∅ τ a b) ^ 2) ^ 2)
      (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s hM_pdb.sq
  have hfg : Integrable (fun w ↦ ((skScaledMatrix s w i k) ^ 2 - t / N) ^ 2 *
      (skTwoPt (skScaledMatrix s w) h ∅ ∅ τ a b) ^ 2) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s (hQ_pdb.mul hM_pdb)
  have hf2_bd : ∫ w, (((skScaledMatrix s w i k) ^ 2 - t / N) ^ 2) ^ 2 ∂skStdMeasure N ≤
      C_g / (N : ℝ) ^ 4 := by
    simpa only [← pow_mul] using sq_sub_mean_pow_four_integral_le ht0 ht1 hki
  have hg2_bd : ∫ w, ((skTwoPt (skScaledMatrix s w) h ∅ ∅ τ a b) ^ 2) ^ 2 ∂skStdMeasure N ≤
      C₄ / (N : ℝ) := by
    simpa only [← pow_mul] using hbd₄
  have hcs := integral_mul_le_sqrt_of_sq_le hf2 hg2 hfg
    (div_pos hCg_pos (pow_pos hNpos 4)) (div_pos hC₄ hNpos) hf2_bd hg2_bd
  have hsqrt_eq : √((C_g / (N : ℝ) ^ 4) * (C₄ / (N : ℝ))) =
      √(C_g * C₄) / (N : ℝ) ^ (5 / 2 : ℝ) := by
    have hden : (N : ℝ) ^ 4 * (N : ℝ) = ((N : ℝ) ^ (5 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_two ((N : ℝ) ^ (5 / 2 : ℝ)), ← Real.rpow_mul hNpos.le]; norm_num; ring
    rw [div_mul_div_comm, hden, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  exact hcs.trans_eq hsqrt_eq

end UniformBondDerivativesAndDoubleIBP

section CenteredVarianceFluctuationBounds

/-- Centered bond-variance fluctuation $L^2$ bound for $\sum_{k \ne i} (g_{ik}^2 - t/N) m_{jk}
m_k m_i$ at $0 \le t < \log 2$. -/
theorem sum_skScaledMatrix_sq_sub_mean_mul_twoPt_mag_sq_integral_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) {i j : Fin N}, i ≠ j →
        ∫ w, (∑ k ∈ Finset.univ.erase i,
          ((skScaledMatrix (fun _ ↦ t) w i k) ^ 2 - t / (N : ℝ)) *
            (skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ j k *
              skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ k *
              skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i)) ^ 2
          ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε) := by
  obtain ⟨C₄, hC₄, hbd₄⟩ := skTwoPt_pow_four_integral_le ht0 ht1
  let B_mag := skExpectDerivBound 4
  let B_two := skTwoPtDerivBound 4
  let M_F : ℝ := (2 : ℝ) ^ 4 * ((2 : ℝ) ^ 4 * B_two * B_mag) * B_mag
  let M_G : ℝ := (2 : ℝ) ^ 4 * M_F * M_F
  let C_g : ℝ := 848 * (Real.log 2) ^ 4 + 1
  let C : ℝ := 8 * (Real.log 2) ^ 2 + √(C_g * C₄) + M_G * (Real.log 2) ^ 4 + 1
  have hMF_nn : 0 ≤ M_F := by
    have hb1 := skExpectDerivBound_nonneg 4
    have hb2 : 0 ≤ B_two := by dsimp [B_two, skTwoPtDerivBound]; positivity
    dsimp [M_F]; positivity
  have hMG_nn : 0 ≤ M_G := by dsimp [M_G]; positivity
  have hC_pos : 0 < C := by
    have hCg : 0 ≤ C_g := by dsimp [C_g]; positivity
    dsimp [C]; positivity
  refine ⟨1 / 2, by norm_num, fun ε hε ↦ ⟨C, hC_pos, fun N h τ i j hij ↦ ?_⟩⟩
  let s : SKBond N → ℝ := fun _ ↦ t
  let g (w : SKBond N → ℝ) := skScaledMatrix s w
  let S := Finset.univ.erase i
  let F (k : Fin N) (g' : Fin N → Fin N → ℝ) : ℝ :=
    skTwoPt g' h ∅ ∅ τ j k * skMag g' h ∅ ∅ τ k * skMag g' h ∅ ∅ τ i
  let term (k : Fin N) (w : SKBond N → ℝ) : ℝ := ((g w i k) ^ 2 - t / N) * F k (g w)
  have hF_ubd (k : Fin N) : HasUniformBondDerivs 4 M_F (F k) :=
    ((hasUniformBondDerivs_skTwoPt 4 h τ j k).mul
      (hasUniformBondDerivs_skMag 4 h τ k)).mul (hasUniformBondDerivs_skMag 4 h τ i)
  have hQ_pdb (k : Fin N) : PolyDerivBounded (fun g' : Fin N → Fin N → ℝ ↦ (g' i k) ^ 2 - t / N) :=
    (polyDerivBounded_entry i k).sq.sub (polyDerivBounded_const (t / N))
  have hdiag_int (k : Fin N) : Integrable (fun w ↦ (term k w) ^ 2) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s ((hQ_pdb k).mul (hF_ubd k).pdb).sq
  have hoff_int (k l : Fin N) : Integrable (fun w ↦ term k w * term l w) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s
      (((hQ_pdb k).mul (hF_ubd k).pdb).mul ((hQ_pdb l).mul (hF_ubd l).pdb))
  have hexp (w : SKBond N → ℝ) : (∑ k ∈ S, term k w) ^ 2 =
      (∑ k ∈ S, (term k w) ^ 2) + ∑ k ∈ S, ∑ l ∈ S.erase k, term k w * term l w := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [← Finset.add_sum_erase S (fun l ↦ term k w * term l w) hk, ← sq]
  change ∫ w, (∑ k ∈ S, term k w) ^ 2 ∂skStdMeasure N ≤ _
  simp_rw [hexp]
  rw [integral_add (integrable_finsetSum S fun k _ ↦ hdiag_int k)
      (integrable_finsetSum S fun k _ ↦ integrable_finsetSum (S.erase k) fun l _ ↦ hoff_int k l),
    integral_finsetSum S fun k _ ↦ hdiag_int k,
    integral_finsetSum S fun k _ ↦ integrable_finsetSum (S.erase k) fun l _ ↦ hoff_int k l]
  simp_rw [integral_finsetSum _ fun l _ ↦ hoff_int _ l]
  have hNpos : (0 : ℝ) < N := nat_pos_of_ne_tb hij
  have hN1 : (1 : ℝ) ≤ N := by
    have : 2 ≤ N := Nat.succ_le_of_lt (by simpa using Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩)
    exact_mod_cast (by omega : 1 ≤ N)
  have hj_mem : j ∈ S := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase S (fun k ↦ ∫ w, (term k w) ^ 2 ∂skStdMeasure N) hj_mem]
  have hdiag_j : ∫ w, (term j w) ^ 2 ∂skStdMeasure N ≤
      (8 * (Real.log 2) ^ 2) / (N : ℝ) ^ 2 := by
    have hFj_le (w : SKBond N → ℝ) : (F j (g w)) ^ 2 ≤ 1 := by
      have h1 := abs_skTwoPt_self_le_one (g w) h ∅ ∅ τ j
      have h2 := abs_skMag_le_one (g w) h ∅ ∅ τ j
      have h3 := abs_skMag_le_one (g w) h ∅ ∅ τ i
      have habs : |F j (g w)| ≤ 1 := by
        dsimp [F]; rw [abs_mul, abs_mul]
        calc |skTwoPt (g w) h ∅ ∅ τ j j| * |skMag (g w) h ∅ ∅ τ j| * |skMag (g w) h ∅ ∅ τ i|
            ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one)
                h3 (abs_nonneg _) (by norm_num)
          _ = 1 := by norm_num
      have := abs_le.mp habs; nlinarith
    have him := integral_mono (hdiag_int j)
      (integrable_comp_skScaledMatrix_of_polyDerivBounded s (hQ_pdb j).sq) fun w ↦ by
        dsimp [term]; rw [mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _) (hFj_le w)
    exact him.trans (sq_sub_mean_sq_integral_le ht0 ht1 hij.symm)
  have hdiag_off : ∑ k ∈ S.erase j, ∫ w, (term k w) ^ 2 ∂skStdMeasure N ≤
      √(C_g * C₄) / (N : ℝ) ^ (3 / 2 : ℝ) := by
    have hterm_k (k : Fin N) (hk : k ∈ S.erase j) :
        ∫ w, (term k w) ^ 2 ∂skStdMeasure N ≤ √(C_g * C₄) / (N : ℝ) ^ (5 / 2 : ℝ) := by
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      have hFk_le (w : SKBond N → ℝ) : (F k (g w)) ^ 2 ≤ (skTwoPt (g w) h ∅ ∅ τ j k) ^ 2 := by
        have hm1 : (skMag (g w) h ∅ ∅ τ k) ^ 2 ≤ 1 := by
          have := abs_le.mp (abs_skMag_le_one (g w) h ∅ ∅ τ k); nlinarith
        have hm2 : (skMag (g w) h ∅ ∅ τ i) ^ 2 ≤ 1 := by
          have := abs_le.mp (abs_skMag_le_one (g w) h ∅ ∅ τ i); nlinarith
        dsimp [F]; rw [mul_pow, mul_pow]
        exact (mul_le_of_le_one_right (by positivity) hm2).trans
          (mul_le_of_le_one_right (sq_nonneg _) hm1)
      have hM2_pdb : PolyDerivBounded
          (fun g' : Fin N → Fin N → ℝ ↦ ((g' i k) ^ 2 - t / N) ^ 2 *
            (skTwoPt g' h ∅ ∅ τ j k) ^ 2) :=
        (hQ_pdb k).sq.mul (polyDerivBounded_skTwoPt h ∅ ∅ τ j k).sq
      have him := integral_mono (hdiag_int k)
        (integrable_comp_skScaledMatrix_of_polyDerivBounded s hM2_pdb) fun w ↦ by
          dsimp [term]; rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (hFk_le w) (sq_nonneg _)
      exact him.trans (sq_sub_mean_sq_mul_skTwoPt_sq_integral_le ht0 ht1 h τ hki hC₄
        (hbd₄ N h (fun _ ↦ ⟨ht0, le_rfl⟩) ∅ ∅ hkj.symm τ) hNpos)
    have hNexp : (N : ℝ) ^ (5 / 2 : ℝ) = (N : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) := by
      rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hNpos, Real.rpow_one]
    calc ∑ k ∈ S.erase j, ∫ w, (term k w) ^ 2 ∂skStdMeasure N
        ≤ (N : ℝ) * (√(C_g * C₄) / (N : ℝ) ^ (5 / 2 : ℝ)) :=
          finset_sum_le_nat_mul (S.erase j) (by positivity) hterm_k
      _ = √(C_g * C₄) / (N : ℝ) ^ (3 / 2 : ℝ) := by rw [hNexp]; field_simp [hNpos.ne']
  have hoff_sum : ∑ k ∈ S, ∑ l ∈ S.erase k, ∫ w, term k w * term l w ∂skStdMeasure N ≤
      (M_G * (Real.log 2) ^ 4) / (N : ℝ) ^ 2 := by
    have hoff_kl (k : Fin N) (hk : k ∈ S) (l : Fin N) (hl : l ∈ S.erase k) :
        ∫ w, term k w * term l w ∂skStdMeasure N ≤
          (M_G * (Real.log 2) ^ 4) / (N : ℝ) ^ 4 := by
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      have hlk : l ≠ k := Finset.ne_of_mem_erase hl
      have hli : l ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
      have hrew : (fun w ↦ term k w * term l w) = fun w ↦
          ((g w i k) ^ 2 - t / N) * (((g w i l) ^ 2 - t / N) * (F k (g w) * F l (g w))) :=
        funext fun _ ↦ by dsimp [term]; ring
      rw [hrew]
      have hbd := integral_offdiag_sq_sub_mean_mul_le ht0 hki hli hlk
        ((hF_ubd k).mul (hF_ubd l))
      have ht4 : t ^ 4 ≤ (Real.log 2) ^ 4 := pow_le_pow_left₀ ht0 ht1.le 4
      calc ∫ w, ((g w i k) ^ 2 - t / N) * (((g w i l) ^ 2 - t / N) *
              (F k (g w) * F l (g w))) ∂skStdMeasure N
          ≤ M_G * (t / N) ^ 4 := hbd
        _ = (M_G * t ^ 4) / (N : ℝ) ^ 4 := by ring
        _ ≤ (M_G * (Real.log 2) ^ 4) / (N : ℝ) ^ 4 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht4 hMG_nn) (by positivity)
    calc ∑ k ∈ S, ∑ l ∈ S.erase k, ∫ w, term k w * term l w ∂skStdMeasure N
        ≤ (N : ℝ) * ((N : ℝ) * ((M_G * (Real.log 2) ^ 4) / (N : ℝ) ^ 4)) :=
          finset_sum_le_nat_mul S (by positivity) fun k hk ↦
            finset_sum_le_nat_mul (S.erase k) (by positivity) (hoff_kl k hk)
      _ = (M_G * (Real.log 2) ^ 4) / (N : ℝ) ^ 2 := by field_simp [hNpos.ne']
  have hb1 : (8 * (Real.log 2) ^ 2) / (N : ℝ) ^ 2 ≤
      (8 * (Real.log 2) ^ 2) / (N : ℝ) ^ (1 + ε) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by simpa [Real.rpow_two] using
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hε.2] : 1 + ε ≤ 2))
  have hb2 : √(C_g * C₄) / (N : ℝ) ^ (3 / 2 : ℝ) ≤ √(C_g * C₄) / (N : ℝ) ^ (1 + ε) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hε.2] : 1 + ε ≤ 3 / 2))
  have hb3 : (M_G * (Real.log 2) ^ 4) / (N : ℝ) ^ 2 ≤
      (M_G * (Real.log 2) ^ 4) / (N : ℝ) ^ (1 + ε) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by simpa [Real.rpow_two] using
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hε.2] : 1 + ε ≤ 2))
  have h1_pos : (0 : ℝ) ≤ 1 / (N : ℝ) ^ (1 + ε) := by positivity
  calc (∫ w, (term j w) ^ 2 ∂skStdMeasure N +
          ∑ k ∈ S.erase j, ∫ w, (term k w) ^ 2 ∂skStdMeasure N) +
        ∑ k ∈ S, ∑ l ∈ S.erase k, ∫ w, term k w * term l w ∂skStdMeasure N
      ≤ ((8 * (Real.log 2) ^ 2) / (N : ℝ) ^ (1 + ε) + √(C_g * C₄) / (N : ℝ) ^ (1 + ε)) +
          (M_G * (Real.log 2) ^ 4) / (N : ℝ) ^ (1 + ε) :=
        add_le_add (add_le_add (hdiag_j.trans hb1) (hdiag_off.trans hb2)) (hoff_sum.trans hb3)
    _ ≤ C / (N : ℝ) ^ (1 + ε) := by
        have hid : ((8 * (Real.log 2) ^ 2) / (N : ℝ) ^ (1 + ε) +
            √(C_g * C₄) / (N : ℝ) ^ (1 + ε)) +
            (M_G * (Real.log 2) ^ 4) / (N : ℝ) ^ (1 + ε) + 1 / (N : ℝ) ^ (1 + ε) =
            C / (N : ℝ) ^ (1 + ε) := by dsimp [C]; ring
        linarith

/-- Centered bond-variance fluctuation $L^2$ bound for $\sum_{k \ne i} (g_{ik}^2 - t/N)
(1 - m_k^2) m_{ij}$ at $0 \le t < \log 2$. -/
theorem sum_skScaledMatrix_sq_sub_mean_mul_var_twoPt_sq_integral_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) {i j : Fin N}, i ≠ j →
        ∫ w, (∑ k ∈ Finset.univ.erase i,
          ((skScaledMatrix (fun _ ↦ t) w i k) ^ 2 - t / (N : ℝ)) *
            ((1 - skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ k ^ 2) *
              skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i j)) ^ 2
          ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε) := by
  obtain ⟨C₄, hC₄, hbd₄⟩ := skTwoPt_pow_four_integral_le ht0 ht1
  let B_mag := skExpectDerivBound 4
  let B_two := skTwoPtDerivBound 4
  let M_var : ℝ := |(1 : ℝ)| + (2 : ℝ) ^ 4 * B_mag * B_mag
  let M_F : ℝ := (2 : ℝ) ^ 4 * M_var * B_two
  let M_G : ℝ := (2 : ℝ) ^ 4 * M_F * M_F
  let C_g : ℝ := 848 * (Real.log 2) ^ 4 + 1
  let C : ℝ := √(C_g * C₄) + M_G * (Real.log 2) ^ 4 + 1
  have hMG_nn : 0 ≤ M_G := by
    have hb1 := skExpectDerivBound_nonneg 4
    have hb2 : 0 ≤ B_two := by dsimp [B_two, skTwoPtDerivBound]; positivity
    have hmv : 0 ≤ M_var := by dsimp [M_var]; positivity
    have hmf : 0 ≤ M_F := by dsimp [M_F]; positivity
    dsimp [M_G]; positivity
  have hC_pos : 0 < C := by
    have hCg : 0 ≤ C_g := by dsimp [C_g]; positivity
    dsimp [C]; positivity
  refine ⟨1 / 2, by norm_num, fun ε hε ↦ ⟨C, hC_pos, fun N h τ i j hij ↦ ?_⟩⟩
  let s : SKBond N → ℝ := fun _ ↦ t
  let g (w : SKBond N → ℝ) := skScaledMatrix s w
  let S := Finset.univ.erase i
  let F (k : Fin N) (g' : Fin N → Fin N → ℝ) : ℝ :=
    (1 - skMag g' h ∅ ∅ τ k ^ 2) * skTwoPt g' h ∅ ∅ τ i j
  let term (k : Fin N) (w : SKBond N → ℝ) : ℝ := ((g w i k) ^ 2 - t / N) * F k (g w)
  have hF_ubd (k : Fin N) : HasUniformBondDerivs 4 M_F (F k) := by
    have hsq_eq : (fun g' : Fin N → Fin N → ℝ ↦ skMag g' h ∅ ∅ τ k ^ 2) =
        fun g' ↦ skMag g' h ∅ ∅ τ k * skMag g' h ∅ ∅ τ k := funext fun g' ↦ pow_two _
    have hmag2 : HasUniformBondDerivs 4 ((2 : ℝ) ^ 4 * B_mag * B_mag)
        (fun g' ↦ skMag g' h ∅ ∅ τ k ^ 2) := by
      rw [hsq_eq]
      exact (hasUniformBondDerivs_skMag 4 h τ k).mul (hasUniformBondDerivs_skMag 4 h τ k)
    exact ((hasUniformBondDerivs_const 4 1).sub hmag2).mul
      (hasUniformBondDerivs_skTwoPt 4 h τ i j)
  have hQ_pdb (k : Fin N) : PolyDerivBounded (fun g' : Fin N → Fin N → ℝ ↦ (g' i k) ^ 2 - t / N) :=
    (polyDerivBounded_entry i k).sq.sub (polyDerivBounded_const (t / N))
  have hdiag_int (k : Fin N) : Integrable (fun w ↦ (term k w) ^ 2) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s ((hQ_pdb k).mul (hF_ubd k).pdb).sq
  have hoff_int (k l : Fin N) : Integrable (fun w ↦ term k w * term l w) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s
      (((hQ_pdb k).mul (hF_ubd k).pdb).mul ((hQ_pdb l).mul (hF_ubd l).pdb))
  have hexp (w : SKBond N → ℝ) : (∑ k ∈ S, term k w) ^ 2 =
      (∑ k ∈ S, (term k w) ^ 2) + ∑ k ∈ S, ∑ l ∈ S.erase k, term k w * term l w := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [← Finset.add_sum_erase S (fun l ↦ term k w * term l w) hk, ← sq]
  change ∫ w, (∑ k ∈ S, term k w) ^ 2 ∂skStdMeasure N ≤ _
  simp_rw [hexp]
  rw [integral_add (integrable_finsetSum S fun k _ ↦ hdiag_int k)
      (integrable_finsetSum S fun k _ ↦ integrable_finsetSum (S.erase k) fun l _ ↦ hoff_int k l),
    integral_finsetSum S fun k _ ↦ hdiag_int k,
    integral_finsetSum S fun k _ ↦ integrable_finsetSum (S.erase k) fun l _ ↦ hoff_int k l]
  simp_rw [integral_finsetSum _ fun l _ ↦ hoff_int _ l]
  have hNpos : (0 : ℝ) < N := nat_pos_of_ne_tb hij
  have hN1 : (1 : ℝ) ≤ N := by
    have : 2 ≤ N := Nat.succ_le_of_lt (by simpa using Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩)
    exact_mod_cast (by omega : 1 ≤ N)
  have hdiag_sum : ∑ k ∈ S, ∫ w, (term k w) ^ 2 ∂skStdMeasure N ≤
      √(C_g * C₄) / (N : ℝ) ^ (3 / 2 : ℝ) := by
    have hterm_k (k : Fin N) (hk : k ∈ S) :
        ∫ w, (term k w) ^ 2 ∂skStdMeasure N ≤ √(C_g * C₄) / (N : ℝ) ^ (5 / 2 : ℝ) := by
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      have hFk_le (w : SKBond N → ℝ) : (F k (g w)) ^ 2 ≤ (skTwoPt (g w) h ∅ ∅ τ i j) ^ 2 := by
        have hvar : (1 - skMag (g w) h ∅ ∅ τ k ^ 2) ^ 2 ≤ 1 := by
          have := abs_le.mp (abs_skMag_le_one (g w) h ∅ ∅ τ k)
          have hsq1 : skMag (g w) h ∅ ∅ τ k ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg (skMag (g w) h ∅ ∅ τ k)]
        dsimp [F]; rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) hvar
      have hM2_pdb : PolyDerivBounded
          (fun g' : Fin N → Fin N → ℝ ↦ ((g' i k) ^ 2 - t / N) ^ 2 *
            (skTwoPt g' h ∅ ∅ τ i j) ^ 2) :=
        (hQ_pdb k).sq.mul (polyDerivBounded_skTwoPt h ∅ ∅ τ i j).sq
      have him := integral_mono (hdiag_int k)
        (integrable_comp_skScaledMatrix_of_polyDerivBounded s hM2_pdb) fun w ↦ by
          dsimp [term]; rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (hFk_le w) (sq_nonneg _)
      exact him.trans (sq_sub_mean_sq_mul_skTwoPt_sq_integral_le ht0 ht1 h τ hki hC₄
        (hbd₄ N h (fun _ ↦ ⟨ht0, le_rfl⟩) ∅ ∅ hij τ) hNpos)
    have hNexp : (N : ℝ) ^ (5 / 2 : ℝ) = (N : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) := by
      rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hNpos, Real.rpow_one]
    calc ∑ k ∈ S, ∫ w, (term k w) ^ 2 ∂skStdMeasure N
        ≤ (N : ℝ) * (√(C_g * C₄) / (N : ℝ) ^ (5 / 2 : ℝ)) :=
          finset_sum_le_nat_mul S (by positivity) hterm_k
      _ = √(C_g * C₄) / (N : ℝ) ^ (3 / 2 : ℝ) := by rw [hNexp]; field_simp [hNpos.ne']
  have hoff_sum : ∑ k ∈ S, ∑ l ∈ S.erase k, ∫ w, term k w * term l w ∂skStdMeasure N ≤
      (M_G * (Real.log 2) ^ 4) / (N : ℝ) ^ 2 := by
    have hoff_kl (k : Fin N) (hk : k ∈ S) (l : Fin N) (hl : l ∈ S.erase k) :
        ∫ w, term k w * term l w ∂skStdMeasure N ≤
          (M_G * (Real.log 2) ^ 4) / (N : ℝ) ^ 4 := by
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      have hlk : l ≠ k := Finset.ne_of_mem_erase hl
      have hli : l ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
      have hrew : (fun w ↦ term k w * term l w) = fun w ↦
          ((g w i k) ^ 2 - t / N) * (((g w i l) ^ 2 - t / N) * (F k (g w) * F l (g w))) :=
        funext fun _ ↦ by dsimp [term]; ring
      rw [hrew]
      have hbd := integral_offdiag_sq_sub_mean_mul_le ht0 hki hli hlk
        ((hF_ubd k).mul (hF_ubd l))
      have ht4 : t ^ 4 ≤ (Real.log 2) ^ 4 := pow_le_pow_left₀ ht0 ht1.le 4
      calc ∫ w, ((g w i k) ^ 2 - t / N) * (((g w i l) ^ 2 - t / N) *
              (F k (g w) * F l (g w))) ∂skStdMeasure N
          ≤ M_G * (t / N) ^ 4 := hbd
        _ = (M_G * t ^ 4) / (N : ℝ) ^ 4 := by ring
        _ ≤ (M_G * (Real.log 2) ^ 4) / (N : ℝ) ^ 4 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht4 hMG_nn) (by positivity)
    calc ∑ k ∈ S, ∑ l ∈ S.erase k, ∫ w, term k w * term l w ∂skStdMeasure N
        ≤ (N : ℝ) * ((N : ℝ) * ((M_G * (Real.log 2) ^ 4) / (N : ℝ) ^ 4)) :=
          finset_sum_le_nat_mul S (by positivity) fun k hk ↦
            finset_sum_le_nat_mul (S.erase k) (by positivity) (hoff_kl k hk)
      _ = (M_G * (Real.log 2) ^ 4) / (N : ℝ) ^ 2 := by field_simp [hNpos.ne']
  have hb1 : √(C_g * C₄) / (N : ℝ) ^ (3 / 2 : ℝ) ≤ √(C_g * C₄) / (N : ℝ) ^ (1 + ε) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hε.2] : 1 + ε ≤ 3 / 2))
  have hb2 : (M_G * (Real.log 2) ^ 4) / (N : ℝ) ^ 2 ≤
      (M_G * (Real.log 2) ^ 4) / (N : ℝ) ^ (1 + ε) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by simpa [Real.rpow_two] using
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hε.2] : 1 + ε ≤ 2))
  have h1_pos : (0 : ℝ) ≤ 1 / (N : ℝ) ^ (1 + ε) := by positivity
  calc (∑ k ∈ S, ∫ w, (term k w) ^ 2 ∂skStdMeasure N) +
        ∑ k ∈ S, ∑ l ∈ S.erase k, ∫ w, term k w * term l w ∂skStdMeasure N
      ≤ √(C_g * C₄) / (N : ℝ) ^ (1 + ε) + (M_G * (Real.log 2) ^ 4) / (N : ℝ) ^ (1 + ε) :=
        add_le_add (hdiag_sum.trans hb1) (hoff_sum.trans hb2)
    _ ≤ C / (N : ℝ) ^ (1 + ε) := by
        have hid : √(C_g * C₄) / (N : ℝ) ^ (1 + ε) +
            (M_G * (Real.log 2) ^ 4) / (N : ℝ) ^ (1 + ε) + 1 / (N : ℝ) ^ (1 + ε) =
            C / (N : ℝ) ^ (1 + ε) := by dsimp [C]; ring
        linarith

end CenteredVarianceFluctuationBounds

section ClassicalTwoPointTAPEquation

private lemma sq_two_five_le {a b₁ b₂ b₃ b₄ b₅ c : ℝ} (hc : c ^ 2 ≤ 1) :
    (a + c * (2 * b₁ - b₂ - b₃ - b₄ + b₅)) ^ 2 ≤
      2 * a ^ 2 + 10 * (4 * b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 + b₄ ^ 2 + b₅ ^ 2) := by
  let S := 2 * b₁ - b₂ - b₃ - b₄ + b₅
  have h1 : (a + c * S) ^ 2 ≤ 2 * a ^ 2 + 2 * (c * S) ^ 2 := by
    nlinarith [sq_nonneg (a - c * S)]
  have h2 : (c * S) ^ 2 ≤ S ^ 2 := by
    rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg S) hc
  have h3 : S ^ 2 ≤ 5 * (4 * b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 + b₄ ^ 2 + b₅ ^ 2) := by
    dsimp [S]
    nlinarith [sq_nonneg (2 * b₁ + b₂), sq_nonneg (2 * b₁ + b₃),
      sq_nonneg (2 * b₁ + b₄), sq_nonneg (2 * b₁ - b₅),
      sq_nonneg (b₂ - b₃), sq_nonneg (b₂ - b₄), sq_nonneg (b₂ + b₅),
      sq_nonneg (b₃ - b₄), sq_nonneg (b₃ + b₅), sq_nonneg (b₄ + b₅)]
  linarith

private lemma tap_twoPt_pointwise_decomp {N : ℕ} {t h : ℝ} {τ : Fin N → Bool}
    {i j : Fin N} (hN_ne : (N : ℝ) ≠ 0) (g : Fin N → Fin N → ℝ) :
    skTwoPt g h ∅ ∅ τ i j -
      (1 - skMag g h ∅ ∅ τ i ^ 2) *
        ((∑ k ∈ Finset.univ.erase i, g i k * skTwoPt g h ∅ ∅ τ k j) +
          (2 * t / (N : ℝ)) * (skTwoPtMatrix g h τ).mulVec (skMagVec g h τ) j *
            skMag g h ∅ ∅ τ i -
          t * (1 - skOverlapMean g h) * skTwoPt g h ∅ ∅ τ i j) =
      (skTwoPt g h ∅ ∅ τ i j -
        (1 - skMag g h ∅ ∅ τ i ^ 2) *
          ∑ k ∈ Finset.univ.erase i, g i k * skTwoPt g h ∅ {i} τ k j) +
      (1 - skMag g h ∅ ∅ τ i ^ 2) *
        (2 * (∑ k ∈ Finset.univ.erase i,
              ((g i k) ^ 2 - t / (N : ℝ)) *
                (skTwoPt g h ∅ ∅ τ j k * skMag g h ∅ ∅ τ k * skMag g h ∅ ∅ τ i)) -
          (∑ k ∈ Finset.univ.erase i,
              ((g i k) ^ 2 - t / (N : ℝ)) *
                ((1 - skMag g h ∅ ∅ τ k ^ 2) * skTwoPt g h ∅ ∅ τ i j)) -
          (∑ k ∈ Finset.univ.erase i,
              g i k * (skTwoPt g h ∅ ∅ τ k j - skTwoPt g h ∅ {i} τ k j -
                g i k * ((1 - skMag g h ∅ ∅ τ k ^ 2) * skTwoPt g h ∅ ∅ τ i j -
                  2 * skMag g h ∅ ∅ τ i * skMag g h ∅ ∅ τ k * skTwoPt g h ∅ ∅ τ k j))) -
          (2 * t / (N : ℝ)) * (skTwoPt g h ∅ ∅ τ j i * skMag g h ∅ ∅ τ i ^ 2) +
          (t / (N : ℝ)) * ((1 - skMag g h ∅ ∅ τ i ^ 2) * skTwoPt g h ∅ ∅ τ i j)) := by
  have hm_eq (k : Fin N) : skMag g h ∅ ∅ (fun _ ↦ true) k = skMag g h ∅ ∅ τ k := by
    rw [skMag_def, skMag_def, skExpect_empty_left g h ∅ (fun _ ↦ true) τ]
  have hov : t * (1 - skOverlapMean g h) * skTwoPt g h ∅ ∅ τ i j =
      (t / (N : ℝ)) * ((1 - skMag g h ∅ ∅ τ i ^ 2) * skTwoPt g h ∅ ∅ τ i j) +
        ∑ k ∈ Finset.univ.erase i,
          (t / (N : ℝ)) * ((1 - skMag g h ∅ ∅ τ k ^ 2) * skTwoPt g h ∅ ∅ τ i j) := by
    rw [skOverlapMean_def]
    simp_rw [hm_eq]
    have h1 : (1 : ℝ) - (N : ℝ)⁻¹ * ∑ k : Fin N, skMag g h ∅ ∅ τ k ^ 2 =
        (N : ℝ)⁻¹ * ∑ k : Fin N, (1 - skMag g h ∅ ∅ τ k ^ 2) := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp [hN_ne]
    rw [h1]
    have hsum_mul : t * ((N : ℝ)⁻¹ * ∑ k : Fin N, (1 - skMag g h ∅ ∅ τ k ^ 2)) *
        skTwoPt g h ∅ ∅ τ i j =
        ∑ k : Fin N, (t / (N : ℝ)) * ((1 - skMag g h ∅ ∅ τ k ^ 2) * skTwoPt g h ∅ ∅ τ i j) := by
      calc t * ((N : ℝ)⁻¹ * ∑ k : Fin N, (1 - skMag g h ∅ ∅ τ k ^ 2)) * skTwoPt g h ∅ ∅ τ i j
          = ∑ k : Fin N, (t * (N : ℝ)⁻¹) * (1 - skMag g h ∅ ∅ τ k ^ 2) *
              skTwoPt g h ∅ ∅ τ i j := by
            rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
        _ = ∑ k : Fin N,
              (t / (N : ℝ)) * ((1 - skMag g h ∅ ∅ τ k ^ 2) * skTwoPt g h ∅ ∅ τ i j) :=
            Finset.sum_congr rfl fun k _ ↦ by ring
    exact hsum_mul.trans (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
  have hmv : (2 * t / (N : ℝ)) * (skTwoPtMatrix g h τ).mulVec (skMagVec g h τ) j *
        skMag g h ∅ ∅ τ i =
      (2 * t / (N : ℝ)) * (skTwoPt g h ∅ ∅ τ j i * skMag g h ∅ ∅ τ i ^ 2) +
        2 * ∑ k ∈ Finset.univ.erase i,
          (t / (N : ℝ)) * (skTwoPt g h ∅ ∅ τ j k * skMag g h ∅ ∅ τ k * skMag g h ∅ ∅ τ i) := by
    rw [skTwoPtMatrix_mulVec_skMagVec_apply,
      ← Finset.add_sum_erase Finset.univ (fun k ↦ skTwoPt g h ∅ ∅ τ j k * skMag g h ∅ ∅ τ k)
        (Finset.mem_univ i), Finset.mul_sum]
    have hsum : (2 * t / (N : ℝ)) *
        (∑ x ∈ Finset.univ.erase i, skTwoPt g h ∅ ∅ τ j x * skMag g h ∅ ∅ τ x) *
          skMag g h ∅ ∅ τ i =
        ∑ x ∈ Finset.univ.erase i,
          2 * ((t / (N : ℝ)) *
            (skTwoPt g h ∅ ∅ τ j x * skMag g h ∅ ∅ τ x * skMag g h ∅ ∅ τ i)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hsum_id :
      (∑ k ∈ Finset.univ.erase i, g i k * skTwoPt g h ∅ ∅ τ k j) +
        2 * (∑ k ∈ Finset.univ.erase i,
          (t / (N : ℝ)) * (skTwoPt g h ∅ ∅ τ j k * skMag g h ∅ ∅ τ k * skMag g h ∅ ∅ τ i)) -
        (∑ k ∈ Finset.univ.erase i,
          (t / (N : ℝ)) * ((1 - skMag g h ∅ ∅ τ k ^ 2) * skTwoPt g h ∅ ∅ τ i j)) +
        2 * (∑ k ∈ Finset.univ.erase i,
          ((g i k) ^ 2 - t / (N : ℝ)) *
            (skTwoPt g h ∅ ∅ τ j k * skMag g h ∅ ∅ τ k * skMag g h ∅ ∅ τ i)) -
        (∑ k ∈ Finset.univ.erase i,
          ((g i k) ^ 2 - t / (N : ℝ)) * ((1 - skMag g h ∅ ∅ τ k ^ 2) * skTwoPt g h ∅ ∅ τ i j)) -
        (∑ k ∈ Finset.univ.erase i,
          g i k * (skTwoPt g h ∅ ∅ τ k j - skTwoPt g h ∅ {i} τ k j -
            g i k * ((1 - skMag g h ∅ ∅ τ k ^ 2) * skTwoPt g h ∅ ∅ τ i j -
              2 * skMag g h ∅ ∅ τ i * skMag g h ∅ ∅ τ k * skTwoPt g h ∅ ∅ τ k j))) =
      ∑ k ∈ Finset.univ.erase i, g i k * skTwoPt g h ∅ {i} τ k j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [skTwoPt_symm g h ∅ ∅ τ k j]; ring
  rw [hmv, hov]
  linear_combination -(1 - skMag g h ∅ ∅ τ i ^ 2) * hsum_id

/-- **Classical two-point TAP equations**: for $0 \le t < \log 2$, there exists $\varepsilon_0 > 0$
such that for every $\varepsilon \in (0, \varepsilon_0)$ there is $C > 0$ (independent of $N, h,
\tau, i, j$) satisfying
$$\mathbb{E}\Bigl[\Bigl(m_{ij} - (1 - m_i^2)\Bigl(\sum_{k \ne i} g_{ik} m_{kj} +
\frac{2t}{N} (M m)_j m_i - t(1 - q_N) m_{ij}\Bigr)\Bigr)^2\Bigr]
\le \frac{C}{N^{1 + \varepsilon}}$$
for all $i \ne j$. -/
theorem sk_tap_twoPt_equation {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) {i j : Fin N}, i ≠ j →
        ∫ w, (skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i j -
          (1 - skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i ^ 2) *
            ((∑ k ∈ Finset.univ.erase i,
                skScaledMatrix (fun _ ↦ t) w i k *
                  skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ k j) +
              (2 * t / (N : ℝ)) *
                (skTwoPtMatrix (skScaledMatrix (fun _ ↦ t) w) h τ).mulVec
                  (skMagVec (skScaledMatrix (fun _ ↦ t) w) h τ) j *
                skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i -
              t * (1 - skOverlapMean (skScaledMatrix (fun _ ↦ t) w) h) *
                skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i j)) ^ 2
          ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε) := by
  obtain ⟨ε_h, hε_h, hbd_h⟩ := exists_eps_forall_skTwoPt_sub_linear_cavity_sq_integral_le ht0 ht1
  obtain ⟨ε_z, hε_z, hbd_z⟩ := sum_skScaledMatrix_mul_Z_sq_integral_le ht0 ht1
  obtain ⟨ε₁, hε₁, hbd₁⟩ := sum_skScaledMatrix_sq_sub_mean_mul_twoPt_mag_sq_integral_le ht0 ht1
  obtain ⟨ε₂, hε₂, hbd₂⟩ := sum_skScaledMatrix_sq_sub_mean_mul_var_twoPt_sq_integral_le ht0 ht1
  obtain ⟨C_sq, hC_sq, hbd_sq⟩ := skTwoPt_sq_integral_le ht0 ht1
  refine ⟨min (min (min (ε_h / 2) ε_z) (min ε₁ ε₂)) (1 / 2),
    lt_min (lt_min (lt_min (half_pos hε_h) hε_z) (lt_min hε₁ hε₂)) (by norm_num),
    fun ε hε ↦ ?_⟩
  have hε_half : ε ≤ 1 / 2 := hε.2.le.trans (min_le_right _ _)
  have h_lt_left := hε.2.trans_le (min_le_left _ _)
  obtain ⟨C_h, hC_h, hhTAP⟩ := hbd_h (2 * ε) ⟨by linarith [hε.1],
    by linarith [h_lt_left.trans_le ((min_le_left _ _).trans (min_le_left _ _))]⟩
  obtain ⟨C_z, hC_z, hZ⟩ := hbd_z ε ⟨hε.1,
    h_lt_left.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  obtain ⟨C₁, hC₁, hF₁⟩ := hbd₁ ε ⟨hε.1,
    h_lt_left.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨C₂, hC₂, hF₂⟩ := hbd₂ ε ⟨hε.1,
    h_lt_left.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  let C_d : ℝ := (Real.log 2) ^ 2 * C_sq
  let C : ℝ := 2 * C_h + 10 * (4 * C₁ + C₂ + C_z + 4 * C_d + C_d)
  refine ⟨C, by dsimp [C, C_d]; positivity, fun N h τ i j hij ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := nat_pos_of_ne_tb hij
  have hN1 : (1 : ℝ) ≤ N := by
    have : 2 ≤ N := Nat.succ_le_of_lt (by simpa using Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩)
    exact_mod_cast (by omega : 1 ≤ N)
  let s : SKBond N → ℝ := fun _ ↦ t
  let g (w : SKBond N → ℝ) := skScaledMatrix s w
  let S := Finset.univ.erase i
  let A_fn (g' : Fin N → Fin N → ℝ) : ℝ :=
    skTwoPt g' h ∅ ∅ τ i j -
      (1 - skMag g' h ∅ ∅ τ i ^ 2) * ∑ k ∈ S, g' i k * skTwoPt g' h ∅ {i} τ k j
  let B₁_fn (g' : Fin N → Fin N → ℝ) : ℝ :=
    ∑ k ∈ S, ((g' i k) ^ 2 - t / N) *
      (skTwoPt g' h ∅ ∅ τ j k * skMag g' h ∅ ∅ τ k * skMag g' h ∅ ∅ τ i)
  let B₂_fn (g' : Fin N → Fin N → ℝ) : ℝ :=
    ∑ k ∈ S, ((g' i k) ^ 2 - t / N) * ((1 - skMag g' h ∅ ∅ τ k ^ 2) * skTwoPt g' h ∅ ∅ τ i j)
  let B₃_fn (g' : Fin N → Fin N → ℝ) : ℝ :=
    ∑ k ∈ S, g' i k * (skTwoPt g' h ∅ ∅ τ k j - skTwoPt g' h ∅ {i} τ k j -
      g' i k * ((1 - skMag g' h ∅ ∅ τ k ^ 2) * skTwoPt g' h ∅ ∅ τ i j -
        2 * skMag g' h ∅ ∅ τ i * skMag g' h ∅ ∅ τ k * skTwoPt g' h ∅ ∅ τ k j))
  let B₄_fn (g' : Fin N → Fin N → ℝ) : ℝ :=
    (2 * t / N) * (skTwoPt g' h ∅ ∅ τ j i * skMag g' h ∅ ∅ τ i ^ 2)
  let B₅_fn (g' : Fin N → Fin N → ℝ) : ℝ :=
    (t / N) * ((1 - skMag g' h ∅ ∅ τ i ^ 2) * skTwoPt g' h ∅ ∅ τ i j)
  have hvar_pdb (a : Fin N) :
      PolyDerivBounded (fun g' : Fin N → Fin N → ℝ ↦ 1 - skMag g' h ∅ ∅ τ a ^ 2) :=
    (polyDerivBounded_const 1).sub (polyDerivBounded_skMag h ∅ ∅ τ a).sq
  have hQ_pdb (k : Fin N) : PolyDerivBounded (fun g' : Fin N → Fin N → ℝ ↦ (g' i k) ^ 2 - t / N) :=
    (polyDerivBounded_entry i k).sq.sub (polyDerivBounded_const (t / N))
  have hA_pdb : PolyDerivBounded A_fn :=
    (polyDerivBounded_skTwoPt h ∅ ∅ τ i j).sub ((hvar_pdb i).mul
      (polyDerivBounded_sum S fun k _ ↦
        (polyDerivBounded_entry i k).mul (polyDerivBounded_skTwoPt h ∅ {i} τ k j)))
  have hB₁_pdb : PolyDerivBounded B₁_fn :=
    polyDerivBounded_sum S fun k _ ↦ (hQ_pdb k).mul
      (((polyDerivBounded_skTwoPt h ∅ ∅ τ j k).mul (polyDerivBounded_skMag h ∅ ∅ τ k)).mul
        (polyDerivBounded_skMag h ∅ ∅ τ i))
  have hB₂_pdb : PolyDerivBounded B₂_fn :=
    polyDerivBounded_sum S fun k _ ↦
      (hQ_pdb k).mul ((hvar_pdb k).mul (polyDerivBounded_skTwoPt h ∅ ∅ τ i j))
  have hB₃_pdb : PolyDerivBounded B₃_fn :=
    polyDerivBounded_sum S fun k _ ↦ (polyDerivBounded_entry i k).mul
      (((polyDerivBounded_skTwoPt h ∅ ∅ τ k j).sub (polyDerivBounded_skTwoPt h ∅ {i} τ k j)).sub
        ((polyDerivBounded_entry i k).mul
          (((hvar_pdb k).mul (polyDerivBounded_skTwoPt h ∅ ∅ τ i j)).sub
            ((((polyDerivBounded_skMag h ∅ ∅ τ i).smul 2).mul
              (polyDerivBounded_skMag h ∅ ∅ τ k)).mul (polyDerivBounded_skTwoPt h ∅ ∅ τ k j)))))
  have hB₄_pdb : PolyDerivBounded B₄_fn :=
    ((polyDerivBounded_skTwoPt h ∅ ∅ τ j i).mul (polyDerivBounded_skMag h ∅ ∅ τ i).sq).smul
      (2 * t / N)
  have hB₅_pdb : PolyDerivBounded B₅_fn :=
    ((hvar_pdb i).mul (polyDerivBounded_skTwoPt h ∅ ∅ τ i j)).smul (t / N)
  have hLHS_eq (w : SKBond N → ℝ) :
      (skTwoPt (g w) h ∅ ∅ τ i j -
        (1 - skMag (g w) h ∅ ∅ τ i ^ 2) *
          ((∑ k ∈ S, g w i k * skTwoPt (g w) h ∅ ∅ τ k j) +
            (2 * t / (N : ℝ)) * (skTwoPtMatrix (g w) h τ).mulVec (skMagVec (g w) h τ) j *
              skMag (g w) h ∅ ∅ τ i -
            t * (1 - skOverlapMean (g w) h) * skTwoPt (g w) h ∅ ∅ τ i j)) ^ 2 =
        (A_fn (g w) + (1 - skMag (g w) h ∅ ∅ τ i ^ 2) *
          (2 * B₁_fn (g w) - B₂_fn (g w) - B₃_fn (g w) - B₄_fn (g w) + B₅_fn (g w))) ^ 2 :=
    congrArg (· ^ 2) (tap_twoPt_pointwise_decomp hNpos.ne' (g w))
  rw [integral_congr_ae (ae_of_all _ hLHS_eq)]
  have hLHS_pdb : PolyDerivBounded (fun g' ↦ (A_fn g' + (1 - skMag g' h ∅ ∅ τ i ^ 2) *
      (2 * B₁_fn g' - B₂_fn g' - B₃_fn g' - B₄_fn g' + B₅_fn g')) ^ 2) :=
    (hA_pdb.add ((hvar_pdb i).mul
      (((((hB₁_pdb.smul 2).sub hB₂_pdb).sub hB₃_pdb).sub hB₄_pdb).add hB₅_pdb))).sq
  have hA_int := integrable_comp_skScaledMatrix_of_polyDerivBounded s hA_pdb.sq
  have hB₁_int := integrable_comp_skScaledMatrix_of_polyDerivBounded s hB₁_pdb.sq
  have hB₂_int := integrable_comp_skScaledMatrix_of_polyDerivBounded s hB₂_pdb.sq
  have hB₃_int := integrable_comp_skScaledMatrix_of_polyDerivBounded s hB₃_pdb.sq
  have hB₄_int := integrable_comp_skScaledMatrix_of_polyDerivBounded s hB₄_pdb.sq
  have hB₅_int := integrable_comp_skScaledMatrix_of_polyDerivBounded s hB₅_pdb.sq
  let hsumB_int := ((((hB₁_int.const_mul 4).fun_add hB₂_int).fun_add hB₃_int).fun_add
    hB₄_int).fun_add hB₅_int
  have him := integral_mono (integrable_comp_skScaledMatrix_of_polyDerivBounded s hLHS_pdb)
    ((hA_int.const_mul 2).fun_add (hsumB_int.const_mul 10)) fun w ↦ by
      have hc : (1 - skMag (g w) h ∅ ∅ τ i ^ 2) ^ 2 ≤ 1 := by
        have := abs_le.mp (abs_skMag_le_one (g w) h ∅ ∅ τ i)
        have hsq1 : skMag (g w) h ∅ ∅ τ i ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (skMag (g w) h ∅ ∅ τ i)]
      exact sq_two_five_le hc
  rw [integral_add (hA_int.const_mul 2) (hsumB_int.const_mul 10), integral_const_mul,
    integral_const_mul,
    integral_add (((hB₁_int.const_mul 4).fun_add hB₂_int).fun_add hB₃_int |>.fun_add hB₄_int)
      hB₅_int,
    integral_add (((hB₁_int.const_mul 4).fun_add hB₂_int).fun_add hB₃_int) hB₄_int,
    integral_add ((hB₁_int.const_mul 4).fun_add hB₂_int) hB₃_int,
    integral_add (hB₁_int.const_mul 4) hB₂_int, integral_const_mul] at him
  have bA : ∫ w, (A_fn (g w)) ^ 2 ∂skStdMeasure N ≤ C_h / (N : ℝ) ^ (1 + ε) := by
    simpa only [show 1 + (2 * ε) / 2 = 1 + ε by ring] using hhTAP N h τ hij
  have b1 : ∫ w, (B₁_fn (g w)) ^ 2 ∂skStdMeasure N ≤ C₁ / (N : ℝ) ^ (1 + ε) := hF₁ N h τ hij
  have b2 : ∫ w, (B₂_fn (g w)) ^ 2 ∂skStdMeasure N ≤ C₂ / (N : ℝ) ^ (1 + ε) := hF₂ N h τ hij
  have b3 : ∫ w, (B₃_fn (g w)) ^ 2 ∂skStdMeasure N ≤ C_z / (N : ℝ) ^ (1 + ε) := hZ N h τ hij
  have hsq_ij : ∫ w, (skTwoPt (g w) h ∅ ∅ τ i j) ^ 2 ∂skStdMeasure N ≤ C_sq / (N : ℝ) :=
    hbd_sq N h (fun _ ↦ ⟨ht0, le_rfl⟩) ∅ ∅ hij τ
  have ht2 : t ^ 2 ≤ (Real.log 2) ^ 2 := pow_le_pow_left₀ ht0 ht1.le 2
  have hN3_le : (N : ℝ) ^ (1 + ε) ≤ (N : ℝ) ^ 3 :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num; linarith : 1 + ε ≤ ((3 : ℕ) : ℝ))).trans_eq
      (Real.rpow_natCast (N : ℝ) 3)
  have b4 : ∫ w, (B₄_fn (g w)) ^ 2 ∂skStdMeasure N ≤ (4 * C_d) / (N : ℝ) ^ (1 + ε) := by
    have hm_int := integrable_comp_skScaledMatrix_of_polyDerivBounded s
      (polyDerivBounded_skTwoPt h ∅ ∅ τ i j).sq
    have hm := integral_mono hB₄_int (hm_int.const_mul ((2 * t / N) ^ 2)) fun w ↦ by
      dsimp [B₄_fn]; rw [mul_pow, mul_pow, skTwoPt_symm (g w) h ∅ ∅ τ j i]
      have hm4 : (skMag (g w) h ∅ ∅ τ i ^ 2) ^ 2 ≤ 1 := by
        have := abs_le.mp (abs_skMag_le_one (g w) h ∅ ∅ τ i)
        have hsq1 : skMag (g w) h ∅ ∅ τ i ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (skMag (g w) h ∅ ∅ τ i)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) hm4) (sq_nonneg _)
    rw [integral_const_mul] at hm
    have hbd_N3 : (2 * t / (N : ℝ)) ^ 2 * (C_sq / (N : ℝ)) ≤ (4 * C_d) / (N : ℝ) ^ 3 := by
      calc (2 * t / (N : ℝ)) ^ 2 * (C_sq / (N : ℝ))
          = (4 * t ^ 2 * C_sq) / (N : ℝ) ^ 3 := by ring
        _ ≤ (4 * (Real.log 2) ^ 2 * C_sq) / (N : ℝ) ^ 3 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht2 (by norm_num)) hC_sq.le)
              (by positivity)
        _ = (4 * C_d) / (N : ℝ) ^ 3 := by dsimp [C_d]; ring
    exact (hm.trans (mul_le_mul_of_nonneg_left hsq_ij (sq_nonneg _))).trans
      (hbd_N3.trans (div_le_div_of_nonneg_left (by dsimp [C_d]; positivity)
        (by positivity) hN3_le))
  have b5 : ∫ w, (B₅_fn (g w)) ^ 2 ∂skStdMeasure N ≤ C_d / (N : ℝ) ^ (1 + ε) := by
    have hm_int := integrable_comp_skScaledMatrix_of_polyDerivBounded s
      (polyDerivBounded_skTwoPt h ∅ ∅ τ i j).sq
    have hm := integral_mono hB₅_int (hm_int.const_mul ((t / N) ^ 2)) fun w ↦ by
      dsimp [B₅_fn]; rw [mul_pow, mul_pow]
      have hvar1 : (1 - skMag (g w) h ∅ ∅ τ i ^ 2) ^ 2 ≤ 1 := by
        have := abs_le.mp (abs_skMag_le_one (g w) h ∅ ∅ τ i)
        have hsq1 : skMag (g w) h ∅ ∅ τ i ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (skMag (g w) h ∅ ∅ τ i)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hvar1) (sq_nonneg _)
    rw [integral_const_mul] at hm
    have hbd_N3 : (t / (N : ℝ)) ^ 2 * (C_sq / (N : ℝ)) ≤ C_d / (N : ℝ) ^ 3 := by
      calc (t / (N : ℝ)) ^ 2 * (C_sq / (N : ℝ))
          = (t ^ 2 * C_sq) / (N : ℝ) ^ 3 := by ring
        _ ≤ ((Real.log 2) ^ 2 * C_sq) / (N : ℝ) ^ 3 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht2 hC_sq.le) (by positivity)
        _ = C_d / (N : ℝ) ^ 3 := rfl
    exact (hm.trans (mul_le_mul_of_nonneg_left hsq_ij (sq_nonneg _))).trans
      (hbd_N3.trans (div_le_div_of_nonneg_left (by dsimp [C_d]; positivity)
        (by positivity) hN3_le))
  have hB_comb :
      4 * ∫ w, (B₁_fn (g w)) ^ 2 ∂skStdMeasure N +
        ∫ w, (B₂_fn (g w)) ^ 2 ∂skStdMeasure N +
        ∫ w, (B₃_fn (g w)) ^ 2 ∂skStdMeasure N +
        ∫ w, (B₄_fn (g w)) ^ 2 ∂skStdMeasure N +
        ∫ w, (B₅_fn (g w)) ^ 2 ∂skStdMeasure N ≤
      (4 * C₁ + C₂ + C_z + 4 * C_d + C_d) / (N : ℝ) ^ (1 + ε) := by
    calc _ ≤ 4 * (C₁ / (N : ℝ) ^ (1 + ε)) + C₂ / (N : ℝ) ^ (1 + ε) +
            C_z / (N : ℝ) ^ (1 + ε) + (4 * C_d) / (N : ℝ) ^ (1 + ε) +
            C_d / (N : ℝ) ^ (1 + ε) :=
          add_le_add (add_le_add (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left b1 (by norm_num)) b2) b3) b4) b5
      _ = (4 * C₁ + C₂ + C_z + 4 * C_d + C_d) / (N : ℝ) ^ (1 + ε) := by ring
  calc ∫ w, (A_fn (g w) + (1 - skMag (g w) h ∅ ∅ τ i ^ 2) *
          (2 * B₁_fn (g w) - B₂_fn (g w) - B₃_fn (g w) - B₄_fn (g w) + B₅_fn (g w))) ^ 2
        ∂skStdMeasure N
      ≤ 2 * ∫ w, (A_fn (g w)) ^ 2 ∂skStdMeasure N +
          10 * (4 * ∫ w, (B₁_fn (g w)) ^ 2 ∂skStdMeasure N +
            ∫ w, (B₂_fn (g w)) ^ 2 ∂skStdMeasure N +
            ∫ w, (B₃_fn (g w)) ^ 2 ∂skStdMeasure N +
            ∫ w, (B₄_fn (g w)) ^ 2 ∂skStdMeasure N +
            ∫ w, (B₅_fn (g w)) ^ 2 ∂skStdMeasure N) := him
    _ ≤ 2 * (C_h / (N : ℝ) ^ (1 + ε)) +
          10 * ((4 * C₁ + C₂ + C_z + 4 * C_d + C_d) / (N : ℝ) ^ (1 + ε)) :=
        add_le_add (mul_le_mul_of_nonneg_left bA (by norm_num))
          (mul_le_mul_of_nonneg_left hB_comb (by norm_num))
    _ = C / (N : ℝ) ^ (1 + ε) := by dsimp [C]; ring

/-- Law-invariant formulation of `Papers.arxiv_2102_10178.sk_tap_twoPt_equation` on any
probability space `(Ω, P)` carrying symmetric zero-diagonal couplings with independent
$\mathcal{N}(0, t/N)$ off-diagonal bonds. -/
theorem sk_tap_twoPt_equation_of_hasLaw.{u} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
        {g : Ω → Fin N → Fin N → ℝ},
        (∀ ω a b, g ω b a = g ω a b) →
        (∀ ω a, g ω a a = 0) →
        iIndepFun (fun (e : SKBond N) ω ↦ g ω e.1.1 e.1.2) P →
        (∀ e : SKBond N,
          HasLaw (fun ω ↦ g ω e.1.1 e.1.2)
            (gaussianReal 0 ⟨t / N, div_nonneg ht0 (Nat.cast_nonneg N)⟩) P) →
        ∀ (h : ℝ) (τ : Fin N → Bool) {i j : Fin N}, i ≠ j →
          ∫ ω, (skTwoPt (g ω) h ∅ ∅ τ i j -
            (1 - skMag (g ω) h ∅ ∅ τ i ^ 2) *
              ((∑ k ∈ Finset.univ.erase i,
                  g ω i k * skTwoPt (g ω) h ∅ ∅ τ k j) +
                (2 * t / (N : ℝ)) *
                  (skTwoPtMatrix (g ω) h τ).mulVec (skMagVec (g ω) h τ) j *
                  skMag (g ω) h ∅ ∅ τ i -
                t * (1 - skOverlapMean (g ω) h) *
                  skTwoPt (g ω) h ∅ ∅ τ i j)) ^ 2 ∂P ≤
            C / (N : ℝ) ^ (1 + ε) := by
  obtain ⟨ε₀, hε₀, hbd⟩ := sk_tap_twoPt_equation ht0 ht1
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, hbdC⟩ := hbd ε hε
  refine ⟨C, hC, fun {Ω} _ {P N g} hsym hdiag hindep hlaw h τ i j hij ↦ ?_⟩
  let Φ (M : Fin N → Fin N → ℝ) : ℝ :=
    (skTwoPt M h ∅ ∅ τ i j -
      (1 - skMag M h ∅ ∅ τ i ^ 2) *
        ((∑ k ∈ Finset.univ.erase i, M i k * skTwoPt M h ∅ ∅ τ k j) +
          (2 * t / (N : ℝ)) * (skTwoPtMatrix M h τ).mulVec (skMagVec M h τ) j *
            skMag M h ∅ ∅ τ i -
          t * (1 - skOverlapMean M h) * skTwoPt M h ∅ ∅ τ i j)) ^ 2
  have hcont : Continuous Φ := by
    have hc_two (a b : Fin N) : Continuous (fun M : Fin N → Fin N → ℝ ↦ skTwoPt M h ∅ ∅ τ a b) :=
      (contDiff_skTwoPt (n := 0) h ∅ ∅ τ a b).continuous
    have hc_mag (τ' : Fin N → Bool) (a : Fin N) :
        Continuous (fun M : Fin N → Fin N → ℝ ↦ skMag M h ∅ ∅ τ' a) :=
      (contDiff_skMag (n := 0) h ∅ ∅ τ' a).continuous
    have hc_mv : Continuous (fun M : Fin N → Fin N → ℝ ↦
        (skTwoPtMatrix M h τ).mulVec (skMagVec M h τ) j) := by
      simp_rw [skTwoPtMatrix_mulVec_skMagVec_apply]
      exact continuous_finsetSum _ fun k _ ↦ (hc_two j k).mul (hc_mag τ k)
    have hc_ov : Continuous (fun M : Fin N → Fin N → ℝ ↦ skOverlapMean M h) := by
      simp_rw [skOverlapMean_def]
      exact continuous_const.mul (continuous_finsetSum _ fun k _ ↦
        (hc_mag (fun _ ↦ true) k).pow 2)
    have hc_cav : Continuous (fun M : Fin N → Fin N → ℝ ↦
        ∑ k ∈ Finset.univ.erase i, M i k * skTwoPt M h ∅ ∅ τ k j) :=
      continuous_finsetSum _ fun k _ ↦
        (((continuous_apply k).comp (continuous_apply i) :
          Continuous fun M : Fin N → Fin N → ℝ ↦ M i k).mul (hc_two k j))
    exact ((hc_two i j).sub
      ((continuous_const.sub ((hc_mag τ i).pow 2)).mul
        ((hc_cav.add ((continuous_const.mul hc_mv).mul (hc_mag τ i))).sub
          ((continuous_const.mul (continuous_const.sub hc_ov)).mul (hc_two i j))))).pow 2
  rw [show (fun ω ↦ (skTwoPt (g ω) h ∅ ∅ τ i j - _) ^ 2) = fun ω ↦ Φ (g ω) from rfl,
    integral_sk_eq_std_of_continuous ht0 hsym hdiag hindep hlaw hcont]
  exact hbdC N h τ hij

/-- Combined classical Thouless–Anderson–Palmer equations on `skStdMeasure N` for
$0 \le t < \log 2$: both the magnetization TAP equation ($O(N^{-1})$) and the off-diagonal
two-point correlation TAP equation ($O(N^{-(1+\varepsilon)})$ for sufficiently small
$\varepsilon > 0$ and $i \ne j$) hold uniformly in $N$, $h$, $\tau$, and the site indices. -/
theorem sk_classical_tap_equations {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    (∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) (i : Fin N),
      ∫ w, (skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i -
        Real.tanh (h + ∑ j ∈ Finset.univ.erase i,
          skScaledMatrix (fun _ ↦ t) w i j *
            skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ j -
          t * (1 - skOverlapMean (skScaledMatrix (fun _ ↦ t) w) h) *
            skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i)) ^ 2
        ∂skStdMeasure N ≤ C / (N : ℝ)) ∧
    (∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) {i j : Fin N}, i ≠ j →
        ∫ w, (skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i j -
          (1 - skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i ^ 2) *
            ((∑ k ∈ Finset.univ.erase i,
                skScaledMatrix (fun _ ↦ t) w i k *
                  skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ k j) +
              (2 * t / (N : ℝ)) *
                (skTwoPtMatrix (skScaledMatrix (fun _ ↦ t) w) h τ).mulVec
                  (skMagVec (skScaledMatrix (fun _ ↦ t) w) h τ) j *
                skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i -
              t * (1 - skOverlapMean (skScaledMatrix (fun _ ↦ t) w) h) *
                skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i j)) ^ 2
          ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε)) :=
  ⟨sk_tap_mag_equation ht0 ht1, sk_tap_twoPt_equation ht0 ht1⟩

/-- Combined classical Thouless–Anderson–Palmer equations on any probability space `(Ω, P)`
carrying independent symmetric zero-diagonal $\mathcal{N}(0, t/N)$ off-diagonal couplings. -/
theorem sk_classical_tap_equations_of_hasLaw.{u} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    (∃ C > (0 : ℝ), ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
      {g : Ω → Fin N → Fin N → ℝ},
      (∀ ω a b, g ω b a = g ω a b) →
      (∀ ω a, g ω a a = 0) →
      iIndepFun (fun (e : SKBond N) ω ↦ g ω e.1.1 e.1.2) P →
      (∀ e : SKBond N,
        HasLaw (fun ω ↦ g ω e.1.1 e.1.2)
          (gaussianReal 0 ⟨t / N, div_nonneg ht0 (Nat.cast_nonneg N)⟩) P) →
      ∀ (h : ℝ) (τ : Fin N → Bool) (i : Fin N),
        ∫ ω, (skMag (g ω) h ∅ ∅ τ i -
          Real.tanh (h + ∑ j ∈ Finset.univ.erase i,
            g ω i j * skMag (g ω) h ∅ ∅ τ j -
            t * (1 - skOverlapMean (g ω) h) * skMag (g ω) h ∅ ∅ τ i)) ^ 2 ∂P ≤
          C / (N : ℝ)) ∧
    (∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
        {g : Ω → Fin N → Fin N → ℝ},
        (∀ ω a b, g ω b a = g ω a b) →
        (∀ ω a, g ω a a = 0) →
        iIndepFun (fun (e : SKBond N) ω ↦ g ω e.1.1 e.1.2) P →
        (∀ e : SKBond N,
          HasLaw (fun ω ↦ g ω e.1.1 e.1.2)
            (gaussianReal 0 ⟨t / N, div_nonneg ht0 (Nat.cast_nonneg N)⟩) P) →
        ∀ (h : ℝ) (τ : Fin N → Bool) {i j : Fin N}, i ≠ j →
          ∫ ω, (skTwoPt (g ω) h ∅ ∅ τ i j -
            (1 - skMag (g ω) h ∅ ∅ τ i ^ 2) *
              ((∑ k ∈ Finset.univ.erase i,
                  g ω i k * skTwoPt (g ω) h ∅ ∅ τ k j) +
                (2 * t / (N : ℝ)) *
                  (skTwoPtMatrix (g ω) h τ).mulVec (skMagVec (g ω) h τ) j *
                  skMag (g ω) h ∅ ∅ τ i -
                t * (1 - skOverlapMean (g ω) h) *
                  skTwoPt (g ω) h ∅ ∅ τ i j)) ^ 2 ∂P ≤
            C / (N : ℝ) ^ (1 + ε)) :=
  ⟨sk_tap_mag_equation_of_hasLaw ht0 ht1, sk_tap_twoPt_equation_of_hasLaw ht0 ht1⟩

end ClassicalTwoPointTAPEquation

end Papers.arxiv_2102_10178
