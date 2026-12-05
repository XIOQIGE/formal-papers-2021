module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "Isochronicity in 1 DOF",
   arXiv:2112.15063, https://arxiv.org/abs/2112.15063, DOI:
   https://doi.org/10.1134/s1560354722020010. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2112_15063.LieOperatorDefs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Normed

/-!
# Truncated Jet Quotients and Dyson Matrix Exponential

Finite-dimensional jet spaces `JetIdx N`, exact Lie homomorphism `adJet N`, strictly
degree-shifting nilpotency, and the Dyson matrix-exponential identity linking `jetDysonSum N H 1`
to `NormedSpace.exp (adJet N H2 + adJet N (HStar H))` for §2.6 of D. Treschev,
*Isochronicity in 1 DOF* (`arXiv:2112.15063v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_15063.JetIdx`, `Papers.arxiv_2112_15063.projJet`,
  `Papers.arxiv_2112_15063.liftJet`, `Papers.arxiv_2112_15063.adJet`,
  `Papers.arxiv_2112_15063.adJet_comm_eq`, `Papers.arxiv_2112_15063.exp_adJet_H2_eq_one`
- `Papers.arxiv_2112_15063.IsDegreeShifting`, `Papers.arxiv_2112_15063.adJetMuProd`,
  `Papers.arxiv_2112_15063.jetDysonSum`, `Papers.arxiv_2112_15063.jetDysonSum_one_eq_exp`

## Source correspondence

From `main.tex` (`arXiv:2112.15063v1`):
- §2.1–§2.6 (lines 293–645): truncated Lie-series flow on finite-degree polynomial jets.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2112_15063

open Finset intervalIntegral
open scoped Matrix

/-! ### 1. Finite-Dimensional Jet Space `JetIdx N` and Truncated Poisson Action `adJet` -/

/-- Finite set of exponent pairs `γ : ℕ × ℕ` of total degree `γ.1 + γ.2 ≤ N`. -/
def jetFinset (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Iic N ×ˢ Finset.Iic N).filter fun γ ↦ γ.1 + γ.2 ≤ N

/-- Membership characterization for `jetFinset N`. -/
@[simp, grind =]
theorem mem_jetFinset_iff {N : ℕ} {γ : ℕ × ℕ} :
    γ ∈ jetFinset N ↔ γ.1 + γ.2 ≤ N := by
  simp only [jetFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic,
    and_iff_right_iff_imp]
  intro h
  exact ⟨by lia, by lia⟩

/-- Subtype of exponent pairs of total degree at most `N`. -/
abbrev JetIdx (N : ℕ) : Type := {γ : ℕ × ℕ // γ ∈ jetFinset N}

/-- Projection from `MvPowerSeries (Fin 2) ℂ` to its jet vector on `JetIdx N`. -/
noncomputable def projJet (N : ℕ) (φ : MvPowerSeries (Fin 2) ℂ) : JetIdx N → ℂ :=
  fun γ ↦ MvPowerSeries.coeff (toFinsupp γ.1) φ

/-- Evaluation of `projJet N φ` at `γ`. -/
@[simp]
theorem projJet_apply (N : ℕ) (φ : MvPowerSeries (Fin 2) ℂ) (γ : JetIdx N) :
    projJet N φ γ = MvPowerSeries.coeff (toFinsupp γ.1) φ := by rfl

/-- Embedding a jet vector `v : JetIdx N → ℂ` into `MvPowerSeries (Fin 2) ℂ` by zero-extension. -/
noncomputable def liftJet (N : ℕ) (v : JetIdx N → ℂ) : MvPowerSeries (Fin 2) ℂ :=
  ∑ γ : JetIdx N, v γ • mu γ.1

/-- `projJet N` is a left inverse to `liftJet N`. -/
theorem projJet_liftJet (N : ℕ) (v : JetIdx N → ℂ) (γ : JetIdx N) :
    projJet N (liftJet N v) γ = v γ := by
  simp only [projJet, liftJet, map_sum, MvPowerSeries.coeff_smul, coeff_mu, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single γ]
  · simp
  · intro δ _ hne
    exact ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h.symm) hne
  · intro h
    exact absurd (Finset.mem_univ γ) h

/-- Coefficient of `liftJet N v` at any exponent pair `β : ℕ × ℕ`. -/
theorem coeff_liftJet (N : ℕ) (v : JetIdx N → ℂ) (β : ℕ × ℕ) :
    MvPowerSeries.coeff (toFinsupp β) (liftJet N v) =
      if h : β ∈ jetFinset N then v ⟨β, h⟩ else 0 := by
  simp only [liftJet, map_sum, MvPowerSeries.coeff_smul, coeff_mu, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨β, h⟩]
    · simp
    · intro δ _ hne
      exact ite_eq_right_iff.mpr fun heq ↦ absurd (Subtype.ext heq.symm) hne
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  · refine Finset.sum_eq_zero fun δ _ ↦ ite_eq_right_iff.mpr fun heq ↦ ?_
    subst heq
    exact absurd δ.2 h

private lemma coeff_pderiv_eq_zero_of_gt {M : ℕ} {φ : MvPowerSeries (Fin 2) ℂ}
    (hφ : ∀ γ : ℕ × ℕ, γ.1 + γ.2 ≤ M + 1 → MvPowerSeries.coeff (toFinsupp γ) φ = 0)
    (i : Fin 2) {δ : ℕ × ℕ} (hδ : δ.1 + δ.2 ≤ M) :
    MvPowerSeries.coeff (toFinsupp δ) (MvPowerSeries.pderiv i φ) = 0 := by
  fin_cases i
  · change MvPowerSeries.coeff (toFinsupp δ) (MvPowerSeries.pderiv 0 φ) = 0
    rw [MvPowerSeries.coeff_pderiv]
    have heq : toFinsupp δ + Finsupp.single 0 1 = toFinsupp (δ.1 + 1, δ.2) := by
      ext j; fin_cases j <;> simp [toFinsupp_apply_zero, toFinsupp_apply_one]
    rw [heq, hφ (δ.1 + 1, δ.2) (by lia), zero_mul]
  · change MvPowerSeries.coeff (toFinsupp δ) (MvPowerSeries.pderiv 1 φ) = 0
    rw [MvPowerSeries.coeff_pderiv]
    have heq : toFinsupp δ + Finsupp.single 1 1 = toFinsupp (δ.1, δ.2 + 1) := by
      ext j; fin_cases j <;> simp [toFinsupp_apply_zero, toFinsupp_apply_one]
    rw [heq, hφ (δ.1, δ.2 + 1) (by lia), zero_mul]

private lemma coeff_zero_pderiv_of_order_two {F : MvPowerSeries (Fin 2) ℂ}
    (hF : ∀ α : ℕ × ℕ, α.1 + α.2 ≤ 1 → MvPowerSeries.coeff (toFinsupp α) F = 0)
    (i : Fin 2) :
    MvPowerSeries.coeff 0 (MvPowerSeries.pderiv i F) = 0 := by
  have h0 : (0 : Fin 2 →₀ ℕ) = toFinsupp (0, 0) := by
    ext j; fin_cases j <;> simp [toFinsupp_apply_zero, toFinsupp_apply_one]
  rw [h0]
  exact coeff_pderiv_eq_zero_of_gt hF i (by lia)

/-- Degree filtration property of `poissonBracket`: if `F` has order `≥ 2` and `φ` vanishes on
`|γ| ≤ N`, then `{F, φ}` vanishes on `|γ| ≤ N`. -/
theorem coeff_poissonBracket_eq_zero_of_order_two {N : ℕ} {F φ : MvPowerSeries (Fin 2) ℂ}
    (hF : ∀ α : ℕ × ℕ, α.1 + α.2 ≤ 1 → MvPowerSeries.coeff (toFinsupp α) F = 0)
    (hφ : ∀ γ : ℕ × ℕ, γ.1 + γ.2 ≤ N → MvPowerSeries.coeff (toFinsupp γ) φ = 0)
    {γ : ℕ × ℕ} (hγ : γ.1 + γ.2 ≤ N) :
    MvPowerSeries.coeff (toFinsupp γ) (poissonBracket F φ) = 0 := by
  rw [poissonBracket_def, MvPowerSeries.coeff_smul, map_sub]
  have hmul : ∀ (i j : Fin 2),
      MvPowerSeries.coeff (toFinsupp γ)
        (MvPowerSeries.pderiv i F * MvPowerSeries.pderiv j φ) = 0 := fun i j ↦ by
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    have hpq_eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
    by_cases hp0 : pq.1 = 0
    · rw [hp0, coeff_zero_pderiv_of_order_two hF i, zero_mul]
    · have hp_deg : 1 ≤ pq.1 0 + pq.1 1 := by
        by_contra hlt
        apply hp0
        ext m; fin_cases m <;> simp_all
      have hq_deg : pq.2 0 + pq.2 1 + 1 ≤ N := by
        have h0 := DFunLike.congr_fun hpq_eq 0
        have h1 := DFunLike.congr_fun hpq_eq 1
        simp only [Finsupp.add_apply, toFinsupp_apply_zero, toFinsupp_apply_one] at h0 h1
        lia
      have hq_eq : pq.2 = toFinsupp (pq.2 0, pq.2 1) := (toFinsupp_of_apply pq.2).symm
      obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by lia⟩
      have hφ' : ∀ α : ℕ × ℕ, α.1 + α.2 ≤ M + 1 → MvPowerSeries.coeff (toFinsupp α) φ = 0 :=
        fun α hα ↦ hφ α (by lia)
      rw [hq_eq, coeff_pderiv_eq_zero_of_gt hφ' j (by lia), mul_zero]
  rw [hmul 1 0, hmul 0 1, sub_self, mul_zero]

/-- Series of order `≥ 2` (`|α| ≤ 1 → coeff α F = 0`). -/
def HasOrderTwo (F : MvPowerSeries (Fin 2) ℂ) : Prop :=
  ∀ α : ℕ × ℕ, α.1 + α.2 ≤ 1 → MvPowerSeries.coeff (toFinsupp α) F = 0

/-- Characterization of `HasOrderTwo`. -/
theorem hasOrderTwo_iff (F : MvPowerSeries (Fin 2) ℂ) :
    HasOrderTwo F ↔ ∀ α : ℕ × ℕ, α.1 + α.2 ≤ 1 → MvPowerSeries.coeff (toFinsupp α) F = 0 := by
  unfold HasOrderTwo
  rfl

/-- For `F` of order `≥ 2`, `projJet N (adHam F (liftJet N (projJet N φ)))` agrees with
`projJet N (adHam F φ)`. -/
theorem projJet_adHam_liftJet_projJet (N : ℕ) {F : MvPowerSeries (Fin 2) ℂ}
    (hF : HasOrderTwo F) (φ : MvPowerSeries (Fin 2) ℂ) :
    projJet N (adHam F (liftJet N (projJet N φ))) = projJet N (adHam F φ) := by
  ext γ
  simp only [projJet_apply]
  rw [← sub_eq_zero, ← map_sub, ← map_sub (adHam F), adHam_apply]
  refine coeff_poissonBracket_eq_zero_of_order_two hF (fun δ hδ ↦ ?_) (mem_jetFinset_iff.mp γ.2)
  rw [map_sub, coeff_liftJet]
  have hmem : δ ∈ jetFinset N := mem_jetFinset_iff.mpr hδ
  simp [hmem]

/-- Matrix representation `adJet N F : Matrix (JetIdx N) (JetIdx N) ℂ` of `adHam F` on jets of
degree `≤ N`. -/
noncomputable def adJet (N : ℕ) (F : MvPowerSeries (Fin 2) ℂ) :
    Matrix (JetIdx N) (JetIdx N) ℂ :=
  Matrix.of fun γ δ ↦ MvPowerSeries.coeff (toFinsupp γ.1) (adHam F (mu δ.1))

/-- Definitional entry formula for `adJet`. -/
@[simp]
theorem adJet_apply (N : ℕ) (F : MvPowerSeries (Fin 2) ℂ) (γ δ : JetIdx N) :
    adJet N F γ δ = MvPowerSeries.coeff (toFinsupp γ.1) (adHam F (mu δ.1)) := by rfl

/-- `adJet N` is linear in `F`: addition. -/
theorem adJet_add (N : ℕ) (F₁ F₂ : MvPowerSeries (Fin 2) ℂ) :
    adJet N (F₁ + F₂) = adJet N F₁ + adJet N F₂ := by
  ext γ δ
  simp [adJet_apply, adHam_add]

/-- `adJet N` is linear in `F`: scalar multiplication. -/
theorem adJet_smul (N : ℕ) (c : ℂ) (F : MvPowerSeries (Fin 2) ℂ) :
    adJet N (c • F) = c • adJet N F := by
  ext γ δ
  simp [adJet_apply, adHam_smul]

/-- `adJet N` is linear in `F`: subtraction. -/
theorem adJet_sub (N : ℕ) (F₁ F₂ : MvPowerSeries (Fin 2) ℂ) :
    adJet N (F₁ - F₂) = adJet N F₁ - adJet N F₂ := by
  rw [sub_eq_add_neg, adJet_add, ← neg_one_smul ℂ F₂, adJet_smul, neg_one_smul, sub_eq_add_neg]

/-- `adJet N` is linear in `F`: zero. -/
@[simp]
theorem adJet_zero (N : ℕ) : adJet N 0 = 0 := by
  have h := adJet_smul N 0 (0 : MvPowerSeries (Fin 2) ℂ)
  simpa using h

/-- `adJet N` distributes over finite sums. -/
theorem adJet_sum {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → MvPowerSeries (Fin 2) ℂ) :
    adJet N (∑ i ∈ s, f i) = ∑ i ∈ s, adJet N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, adJet_add, ih]

/-- Action of `adJet N F` on `projJet N φ` equals `projJet N (adHam F φ)` when `HasOrderTwo F`. -/
theorem adJet_mulVec_projJet (N : ℕ) {F : MvPowerSeries (Fin 2) ℂ} (hF : HasOrderTwo F)
    (φ : MvPowerSeries (Fin 2) ℂ) :
    adJet N F *ᵥ projJet N φ = projJet N (adHam F φ) := by
  rw [← projJet_adHam_liftJet_projJet N hF φ]
  ext γ
  simp only [Matrix.mulVec, dotProduct, adJet_apply, projJet_apply, liftJet, map_sum, map_smul,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun δ _ ↦ mul_comm _ _

/-- Product of `adJet N F₁` and `adJet N F₂` acts on `projJet N φ` as `adHam F₁ (adHam F₂ φ)`. -/
theorem adJet_mul_adJet_of_order_two (N : ℕ) {F₁ F₂ : MvPowerSeries (Fin 2) ℂ}
    (hF₁ : HasOrderTwo F₁) :
    adJet N F₁ * adJet N F₂ =
      Matrix.of fun γ δ ↦ MvPowerSeries.coeff (toFinsupp γ.1) (adHam F₁ (adHam F₂ (mu δ.1))) := by
  ext γ δ
  have h := congrFun (adJet_mulVec_projJet N hF₁ (adHam F₂ (mu δ.1))) γ
  rw [Matrix.mul_apply, Matrix.of_apply, ← projJet_apply N (adHam F₁ (adHam F₂ (mu δ.1))) γ, ← h]
  simp only [Matrix.mulVec, dotProduct, adJet_apply, projJet_apply]

/-- Exact Lie homomorphism property `[adJet N F₁, adJet N F₂] = adJet N {F₁, F₂}` for series of
order `≥ 2`. -/
theorem adJet_comm_eq (N : ℕ) {F₁ F₂ : MvPowerSeries (Fin 2) ℂ}
    (hF₁ : HasOrderTwo F₁) (hF₂ : HasOrderTwo F₂) :
    adJet N F₁ * adJet N F₂ - adJet N F₂ * adJet N F₁ = adJet N (poissonBracket F₁ F₂) := by
  rw [adJet_mul_adJet_of_order_two N hF₁, adJet_mul_adJet_of_order_two N hF₂]
  ext γ δ
  simp only [Matrix.sub_apply, Matrix.of_apply, adJet_apply, ← map_sub]
  have hcomm := LinearMap.congr_fun (comm_adHam_eq_adHam_poissonBracket F₁ F₂) (mu δ.1)
  change MvPowerSeries.coeff (toFinsupp γ.1)
      ((adHam F₁ * adHam F₂ - adHam F₂ * adHam F₁) (mu δ.1)) = _
  rw [hcomm]

/-- `adJet N F` depends only on the coefficients of `F` of total degree `≤ N + 2`. -/
theorem adJet_congr (N : ℕ) {F₁ F₂ : MvPowerSeries (Fin 2) ℂ}
    (h : ∀ α : ℕ × ℕ, α.1 + α.2 ≤ N + 2 →
      MvPowerSeries.coeff (toFinsupp α) F₁ = MvPowerSeries.coeff (toFinsupp α) F₂) :
    adJet N F₁ = adJet N F₂ := by
  ext γ δ
  simp only [adJet_apply, adHam_apply]
  have hsub : poissonBracket F₁ (mu δ.1) - poissonBracket F₂ (mu δ.1) =
      poissonBracket (F₁ - F₂) (mu δ.1) := by
    have ha := poissonBracket_add_left (F₁ - F₂) F₂ (mu δ.1)
    rw [sub_add_cancel] at ha
    linear_combination ha
  rw [← sub_eq_zero, ← map_sub, hsub, poissonBracket_def, MvPowerSeries.coeff_smul, map_sub]
  have hγ : γ.1.1 + γ.1.2 ≤ N := mem_jetFinset_iff.mp γ.2
  have hzero : ∀ α : ℕ × ℕ, α.1 + α.2 ≤ N + 2 →
      MvPowerSeries.coeff (toFinsupp α) (F₁ - F₂) = 0 := fun α hα ↦ by
    rw [map_sub, h α hα, sub_self]
  have hmul : ∀ (i j : Fin 2),
      MvPowerSeries.coeff (toFinsupp γ.1)
        (MvPowerSeries.pderiv i (F₁ - F₂) * MvPowerSeries.pderiv j (mu δ.1)) = 0 := fun i j ↦ by
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    have hpq_eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
    have hp_deg : pq.1 0 + pq.1 1 ≤ N + 1 := by
      have h0 := DFunLike.congr_fun hpq_eq 0
      have h1 := DFunLike.congr_fun hpq_eq 1
      simp only [Finsupp.add_apply, toFinsupp_apply_zero, toFinsupp_apply_one] at h0 h1
      lia
    have hp_eq : pq.1 = toFinsupp (pq.1 0, pq.1 1) := (toFinsupp_of_apply pq.1).symm
    rw [hp_eq, coeff_pderiv_eq_zero_of_gt hzero i hp_deg, zero_mul]
  rw [hmul 1 0, hmul 0 1, sub_self, mul_zero]

/-- `H2` has order `≥ 2`. -/
theorem hasOrderTwo_H2 : HasOrderTwo H2 := by
  intro α hα
  rw [H2_def, MvPowerSeries.coeff_smul, coeff_mu,
    ite_eq_right_iff.mpr fun h ↦ by subst h; lia, mul_zero]

/-- `HStar H` has order `≥ 2`. -/
theorem hasOrderTwo_HStar (H : ℕ × ℕ → ℂ) : HasOrderTwo (HStar H) := by
  intro α hα
  rw [coeff_HStar, ite_eq_right_iff.mpr fun h ↦ by lia]

/-- Any `mu β` with `2 ≤ β.1 + β.2` has order `≥ 2`. -/
theorem hasOrderTwo_mu {β : ℕ × ℕ} (hβ : 2 ≤ β.1 + β.2) : HasOrderTwo (mu β) := by
  intro α hα
  rw [coeff_mu, ite_eq_right_iff.mpr fun h ↦ by subst h; lia]

/-- `adJet N H2` is the diagonal matrix with entries `eigenvalue γ.1`. -/
theorem adJet_H2_eq_diagonal (N : ℕ) :
    adJet N H2 = Matrix.diagonal (fun γ : JetIdx N ↦ eigenvalue γ.1) := by
  ext γ δ
  rw [adJet_apply, adHam_H2_apply_mu, MvPowerSeries.coeff_smul, coeff_mu, Matrix.diagonal_apply]
  by_cases h : γ = δ
  · subst h; simp
  · have hval : γ.1 ≠ δ.1 := fun hv ↦ h (Subtype.ext hv)
    simp [h, hval]

/-- Exponential `exp (c • adJet N H2)` equals the diagonal matrix of
`Complex.exp (c * eigenvalue γ.1)`. -/
theorem exp_smul_adJet_H2 (N : ℕ) (c : ℂ) :
    NormedSpace.exp (c • adJet N H2) =
      Matrix.diagonal (fun γ : JetIdx N ↦ Complex.exp (c * eigenvalue γ.1)) := by
  have hdiag : c • Matrix.diagonal (fun γ : JetIdx N ↦ eigenvalue γ.1) =
      Matrix.diagonal (fun γ : JetIdx N ↦ c * eigenvalue γ.1) := by
    ext γ δ; simp [Matrix.diagonal_apply]
  rw [adJet_H2_eq_diagonal, hdiag, Matrix.exp_diagonal]
  ext γ δ
  simp only [Matrix.diagonal_apply, Pi.exp_def, Complex.exp_eq_exp_ℂ]

/-- Period-1 identity `exp (adJet N H2) = 1` on `JetIdx N`. -/
theorem exp_adJet_H2_eq_one (N : ℕ) :
    NormedSpace.exp (adJet N H2) = 1 := by
  have h := exp_smul_adJet_H2 N 1
  rw [one_smul] at h
  rw [h]
  ext γ δ
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with heq
  · rw [one_mul, eigenvalue_apply]
    let m : ℤ := (γ.1.1 : ℤ) - (γ.1.2 : ℤ)
    have hexp : Complex.I * ((2 * Real.pi : ℝ) : ℂ) * ((γ.1.1 : ℂ) - (γ.1.2 : ℂ)) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [m]; push_cast; ring
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  · rfl

/-- Conjugating `adJet N (mu β)` by `exp (t • adJet N H2)` on the left and
`exp ((-t) • adJet N H2)` on the right multiplies by `exp (t * eigenvalue β)`. -/
theorem exp_adJet_H2_conj_mu (N : ℕ) (β : ℕ × ℕ) (t : ℂ) :
    NormedSpace.exp (t • adJet N H2) * adJet N (mu β) * NormedSpace.exp ((-t) • adJet N H2) =
      Complex.exp (t * eigenvalue β) • adJet N (mu β) := by
  rw [exp_smul_adJet_H2 N t, exp_smul_adJet_H2 N (-t)]
  ext γ δ
  have hdiag_lr :
      ((Matrix.diagonal fun i : JetIdx N ↦ Complex.exp (t * eigenvalue i.1)) * adJet N (mu β) *
        Matrix.diagonal fun i : JetIdx N ↦ Complex.exp (-t * eigenvalue i.1)) γ δ =
      Complex.exp (t * eigenvalue γ.1) * adJet N (mu β) γ δ *
        Complex.exp (-t * eigenvalue δ.1) := by
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  rw [hdiag_lr, Matrix.smul_apply, smul_eq_mul]
  rw [adJet_apply, adHam_apply, poissonBracket_mu, MvPowerSeries.coeff_smul, coeff_mu]
  by_cases hγ : γ.1 = (β.1 + δ.1.1 - 1, β.2 + δ.1.2 - 1)
  · simp only [hγ, ↓reduceIte, mul_one]
    by_cases hzero : (β.2 : ℂ) * (δ.1.1 : ℂ) - (β.1 : ℂ) * (δ.1.2 : ℂ) = 0
    · simp [hzero]
    · have hpos : 1 ≤ β.1 + δ.1.1 ∧ 1 ≤ β.2 + δ.1.2 := by
        rcases β with ⟨b1, b2⟩; rcases δ with ⟨⟨d1, d2⟩, _⟩
        by_contra hbad
        apply hzero
        simp only [not_and_or, not_le] at hbad
        rcases hbad with hb1 | hb2
        · have : b1 = 0 ∧ d1 = 0 := ⟨by lia, by lia⟩
          rcases this with ⟨rfl, rfl⟩; simp
        · have : b2 = 0 ∧ d2 = 0 := ⟨by lia, by lia⟩
          rcases this with ⟨rfl, rfl⟩; simp
      have heig : t * eigenvalue (β.1 + δ.1.1 - 1, β.2 + δ.1.2 - 1) + -t * eigenvalue δ.1 =
          t * eigenvalue β := by
        simp only [eigenvalue_apply]
        rw [Nat.cast_sub hpos.1, Nat.cast_sub hpos.2]
        push_cast; ring
      calc
        Complex.exp (t * eigenvalue (β.1 + δ.1.1 - 1, β.2 + δ.1.2 - 1)) *
            (Complex.I * ((β.2 : ℂ) * (δ.1.1 : ℂ) - (β.1 : ℂ) * (δ.1.2 : ℂ))) *
            Complex.exp (-t * eigenvalue δ.1)
          = (Complex.exp (t * eigenvalue (β.1 + δ.1.1 - 1, β.2 + δ.1.2 - 1)) *
              Complex.exp (-t * eigenvalue δ.1)) *
              (Complex.I * ((β.2 : ℂ) * (δ.1.1 : ℂ) - (β.1 : ℂ) * (δ.1.2 : ℂ))) := by ring
        _ = Complex.exp (t * eigenvalue β) *
              (Complex.I * ((β.2 : ℂ) * (δ.1.1 : ℂ) - (β.1 : ℂ) * (δ.1.2 : ℂ))) := by
              rw [← Complex.exp_add, heig]
  · simp [hγ]

/-! ### 2. Strictly Degree-Increasing Nilpotency and Dyson Expansion on `JetIdx N` -/

/-- A matrix `M` on `JetIdx N` shifts total degree strictly upwards by at least `d`. -/
def IsDegreeShifting {N : ℕ} (d : ℕ) (M : Matrix (JetIdx N) (JetIdx N) ℂ) : Prop :=
  ∀ γ δ : JetIdx N, M γ δ ≠ 0 → δ.1.1 + δ.1.2 + d ≤ γ.1.1 + γ.1.2

/-- Characterization of `IsDegreeShifting`. -/
theorem isDegreeShifting_iff {N : ℕ} (d : ℕ) (M : Matrix (JetIdx N) (JetIdx N) ℂ) :
    IsDegreeShifting d M ↔
      ∀ γ δ : JetIdx N, M γ δ ≠ 0 → δ.1.1 + δ.1.2 + d ≤ γ.1.1 + γ.1.2 := by
  unfold IsDegreeShifting
  rfl

/-- Product of degree-shifting matrices adds shifts. -/
theorem isDegreeShifting_mul {N d₁ d₂ : ℕ} {M₁ M₂ : Matrix (JetIdx N) (JetIdx N) ℂ}
    (h₁ : IsDegreeShifting d₁ M₁) (h₂ : IsDegreeShifting d₂ M₂) :
    IsDegreeShifting (d₁ + d₂) (M₁ * M₂) := by
  intro γ δ hne
  rw [Matrix.mul_apply] at hne
  obtain ⟨η, _, hη⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have h1 := h₁ γ η (left_ne_zero_of_mul hη)
  have h2 := h₂ η δ (right_ne_zero_of_mul hη)
  lia

/-- Any matrix shifting degree by at least `N + 1` on `JetIdx N` is zero. -/
theorem eq_zero_of_isDegreeShifting_succ {N : ℕ} {M : Matrix (JetIdx N) (JetIdx N) ℂ}
    (h : IsDegreeShifting (N + 1) M) : M = 0 := by
  ext γ δ
  by_contra hne
  have hle := h γ δ hne
  have hγ := mem_jetFinset_iff.mp γ.2
  lia

/-- Sum of degree-shifting matrices preserves shift. -/
theorem isDegreeShifting_sum {N d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (JetIdx N) (JetIdx N) ℂ) (hf : ∀ i ∈ s, IsDegreeShifting d (f i)) :
    IsDegreeShifting d (∑ i ∈ s, f i) := by
  intro γ δ hne
  rw [Matrix.sum_apply] at hne
  obtain ⟨i, hi, hfi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact hf i hi γ δ hfi

/-- Scalar multiple preserves degree shift. -/
theorem isDegreeShifting_smul {N d : ℕ} (c : ℂ) {M : Matrix (JetIdx N) (JetIdx N) ℂ}
    (hM : IsDegreeShifting d M) : IsDegreeShifting d (c • M) := by
  intro γ δ hne
  rw [Matrix.smul_apply, smul_eq_mul] at hne
  exact hM γ δ (right_ne_zero_of_mul hne)

/-- Power of a strictly degree-shifting matrix (`d = 1`) shifts degree by `k`. -/
theorem isDegreeShifting_pow {N : ℕ} {M : Matrix (JetIdx N) (JetIdx N) ℂ}
    (hM : IsDegreeShifting 1 M) (k : ℕ) : IsDegreeShifting k (M ^ k) := by
  induction k with
  | zero =>
    intro γ δ hne
    simp only [pow_zero, Matrix.one_apply, ne_eq, ite_eq_right_iff, Classical.not_forall] at hne
    rcases hne with ⟨rfl, _⟩
    lia
  | succ k ih =>
    rw [pow_succ]
    exact isDegreeShifting_mul ih hM

/-- Any `1`-degree-shifting matrix on `JetIdx N` satisfies `M ^ (N + 1) = 0`. -/
theorem pow_succ_eq_zero_of_isDegreeShifting {N : ℕ} {M : Matrix (JetIdx N) (JetIdx N) ℂ}
    (hM : IsDegreeShifting 1 M) : M ^ (N + 1) = 0 :=
  eq_zero_of_isDegreeShifting_succ (isDegreeShifting_pow hM (N + 1))

/-- Any `1`-degree-shifting matrix on `JetIdx N` is nilpotent. -/
theorem isNilpotent_of_isDegreeShifting {N : ℕ} {M : Matrix (JetIdx N) (JetIdx N) ℂ}
    (hM : IsDegreeShifting 1 M) : IsNilpotent M :=
  ⟨N + 1, pow_succ_eq_zero_of_isDegreeShifting hM⟩

/-- `adJet N (mu β)` shifts degree by `1` whenever `3 ≤ β.1 + β.2`. -/
theorem isDegreeShifting_adJet_mu (N : ℕ) {β : ℕ × ℕ} (hβ : 3 ≤ β.1 + β.2) :
    IsDegreeShifting 1 (adJet N (mu β)) := by
  intro γ δ hne
  rw [adJet_apply, adHam_apply, poissonBracket_mu, MvPowerSeries.coeff_smul, coeff_mu] at hne
  by_cases hγ : γ.1 = (β.1 + δ.1.1 - 1, β.2 + δ.1.2 - 1)
  · simp only [hγ, ↓reduceIte, mul_one] at hne
    have hnz : (β.2 : ℂ) * (δ.1.1 : ℂ) - (β.1 : ℂ) * (δ.1.2 : ℂ) ≠ 0 := by
      have hne' : Complex.I * ((β.2 : ℂ) * (δ.1.1 : ℂ) - (β.1 : ℂ) * (δ.1.2 : ℂ)) ≠ 0 := by
        simpa only [smul_eq_mul] using hne
      exact right_ne_zero_of_mul hne'
    have hpos : 1 ≤ β.1 + δ.1.1 ∧ 1 ≤ β.2 + δ.1.2 := by
      rcases β with ⟨b1, b2⟩; rcases δ with ⟨⟨d1, d2⟩, _⟩
      by_contra hbad
      apply hnz
      simp only [not_and_or, not_le] at hbad
      rcases hbad with hb1 | hb2
      · have : b1 = 0 ∧ d1 = 0 := ⟨by lia, by lia⟩
        rcases this with ⟨rfl, rfl⟩; simp
      · have : b2 = 0 ∧ d2 = 0 := ⟨by lia, by lia⟩
        rcases this with ⟨rfl, rfl⟩; simp
    rw [hγ]
    dsimp only
    lia
  · simp [hγ] at hne

/-- Any series `F` of order `≥ 3` (`|α| ≤ 2 → coeff α F = 0`) induces a `1`-degree-shifting
matrix `adJet N F`. -/
theorem isDegreeShifting_adJet_of_order_three (N : ℕ) {F : MvPowerSeries (Fin 2) ℂ}
    (hF : ∀ α : ℕ × ℕ, α.1 + α.2 ≤ 2 → MvPowerSeries.coeff (toFinsupp α) F = 0) :
    IsDegreeShifting 1 (adJet N F) := by
  let s := (jetFinset (N + 2)).filter fun α ↦ 3 ≤ α.1 + α.2
  have hcongr : adJet N F = adJet N (∑ α ∈ s, MvPowerSeries.coeff (toFinsupp α) F • mu α) := by
    refine adJet_congr N fun α hα ↦ ?_
    simp only [map_sum, MvPowerSeries.coeff_smul, coeff_mu, mul_ite, mul_one, mul_zero]
    by_cases hα3 : 3 ≤ α.1 + α.2
    · have hmem : α ∈ s := Finset.mem_filter.mpr ⟨mem_jetFinset_iff.mpr hα, hα3⟩
      rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hne
        exact ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hne
      · intro hm
        exact absurd hmem hm
    · rw [hF α (by lia)]
      symm
      refine Finset.sum_eq_zero fun β hβ ↦ ite_eq_right_iff.mpr fun heq ↦ ?_
      subst heq
      exact absurd (Finset.mem_filter.mp hβ).2 hα3
  rw [hcongr, adJet_sum]
  refine isDegreeShifting_sum s _ fun α hα ↦ ?_
  rw [adJet_smul]
  exact isDegreeShifting_smul _ (isDegreeShifting_adJet_mu N (Finset.mem_filter.mp hα).2)

/-- Ordered product of `adJet N (mu (β j))` on `JetIdx N`. -/
noncomputable def adJetMuProd (N : ℕ) {k : ℕ} (β : Fin k → ℕ × ℕ) :
    Matrix (JetIdx N) (JetIdx N) ℂ :=
  (List.ofFn fun j ↦ adJet N (mu (β j))).prod

/-- Empty product `adJetMuProd N` is `1`. -/
@[simp]
theorem adJetMuProd_zero (N : ℕ) (β : Fin 0 → ℕ × ℕ) :
    adJetMuProd N β = 1 := by
  simp [adJetMuProd]

/-- Init-last product formula for `adJetMuProd`. -/
theorem adJetMuProd_eq_init_mul_last (N : ℕ) {k : ℕ} (β : Fin (k + 1) → ℕ × ℕ) :
    adJetMuProd N β = adJetMuProd N (Fin.init β) * adJet N (mu (β (Fin.last k))) := by
  rw [adJetMuProd, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton, adJetMuProd]
  rfl

/-- Head-tail product formula for `adJetMuProd`. -/
theorem adJetMuProd_succ (N : ℕ) {k : ℕ} (β : Fin (k + 1) → ℕ × ℕ) :
    adJetMuProd N β = adJet N (mu (β 0)) * adJetMuProd N (fun j : Fin k ↦ β j.succ) := by
  rw [adJetMuProd, List.ofFn_succ, List.prod_cons, adJetMuProd]

/-- Action of `adJetMuProd N β` on `projJet N φ` matches `projJet N (adHamMuProd β φ)` whenever
every `β j` has total degree `≥ 2`. -/
theorem adJetMuProd_mulVec_projJet (N : ℕ) {k : ℕ} {β : Fin k → ℕ × ℕ}
    (hβ : ∀ j : Fin k, 2 ≤ (β j).1 + (β j).2) (φ : MvPowerSeries (Fin 2) ℂ) :
    adJetMuProd N β *ᵥ projJet N φ = projJet N (adHamMuProd β φ) := by
  induction k with
  | zero =>
    rw [adJetMuProd_zero, adHamMuProd_zero, Matrix.one_mulVec]
    rfl
  | succ k ih =>
    rw [adJetMuProd_succ, adHamMuProd_succ, ← Matrix.mulVec_mulVec,
      ih (fun j ↦ hβ j.succ), mul_apply_eq_comp, adJet_mulVec_projJet N (hasOrderTwo_mu (hβ 0))]

/-- `adJetMuProd N β` shifts degree by `k` whenever `IsHigherOrderTuple β`. -/
theorem isDegreeShifting_adJetMuProd (N : ℕ) {k : ℕ} {β : Fin k → ℕ × ℕ}
    (hβ : IsHigherOrderTuple β) : IsDegreeShifting k (adJetMuProd N β) := by
  rw [isHigherOrderTuple_iff] at hβ
  induction k with
  | zero =>
    rw [adJetMuProd_zero]
    intro γ δ hne
    simp only [Matrix.one_apply, ne_eq, ite_eq_right_iff, Classical.not_forall] at hne
    rcases hne with ⟨rfl, _⟩
    lia
  | succ k ih =>
    rw [adJetMuProd_eq_init_mul_last]
    exact isDegreeShifting_mul (ih fun j ↦ hβ j.castSucc)
      (isDegreeShifting_adJet_mu N (hβ (Fin.last k)))

/-- Active exponent set of monomials in `HStar H` visible to `adJet N`. -/
def jetPerturbFinset (N : ℕ) : Finset (ℕ × ℕ) :=
  (jetFinset (N + 2)).filter fun β ↦ 3 ≤ β.1 + β.2

/-- Membership characterization for `jetPerturbFinset N`. -/
@[simp, grind =]
theorem mem_jetPerturbFinset_iff {N : ℕ} {β : ℕ × ℕ} :
    β ∈ jetPerturbFinset N ↔ β.1 + β.2 ≤ N + 2 ∧ 3 ≤ β.1 + β.2 := by
  simp [jetPerturbFinset]

/-- Expansion of `adJet N (HStar H)` over `jetPerturbFinset N`. -/
theorem adJet_HStar_eq_sum (N : ℕ) (H : ℕ × ℕ → ℂ) :
    adJet N (HStar H) = ∑ β ∈ jetPerturbFinset N, H β • adJet N (mu β) := by
  have hcongr : adJet N (HStar H) = adJet N (∑ β ∈ jetPerturbFinset N, H β • mu β) := by
    refine adJet_congr N fun α hα ↦ ?_
    simp only [coeff_HStar, map_sum, MvPowerSeries.coeff_smul, coeff_mu, mul_ite, mul_one,
      mul_zero]
    split_ifs with h3
    · have hmem : α ∈ jetPerturbFinset N := mem_jetPerturbFinset_iff.mpr ⟨hα, h3⟩
      rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hne
        exact ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hne
      · intro hm
        exact absurd hmem hm
    · symm
      refine Finset.sum_eq_zero fun β hβ ↦ ite_eq_right_iff.mpr fun heq ↦ ?_
      subst heq
      exact absurd (mem_jetPerturbFinset_iff.mp hβ).2 h3
  rw [hcongr, adJet_sum]
  refine Finset.sum_congr rfl fun β _ ↦ adJet_smul N (H β) (mu β)

/-- Finite set of `m`-tuples taking values in `jetPerturbFinset N`. -/
def jetTupleFinset (N m : ℕ) : Finset (Fin m → ℕ × ℕ) :=
  Fintype.piFinset fun _ : Fin m ↦ jetPerturbFinset N

/-- Membership characterization for `jetTupleFinset N m`. -/
@[simp, grind =]
theorem mem_jetTupleFinset_iff {N m : ℕ} {β : Fin m → ℕ × ℕ} :
    β ∈ jetTupleFinset N m ↔ ∀ j : Fin m, β j ∈ jetPerturbFinset N := by
  simp [jetTupleFinset, Fintype.mem_piFinset]

/-- Finite Dyson series partial sum `Z_N(H, u)` on `JetIdx N`. -/
noncomputable def jetDysonSum (N : ℕ) (H : ℕ × ℕ → ℂ) (u : ℝ) :
    Matrix (JetIdx N) (JetIdx N) ℂ :=
  1 + ∑ m ∈ Finset.Icc 1 N,
    ∑ β ∈ jetTupleFinset N m,
      (hProd H β * phiIterAux m (fun j ↦ eigenvalue (β j)) u) • adJetMuProd N β

/-- Definitional expansion of `jetDysonSum`. -/
theorem jetDysonSum_def (N : ℕ) (H : ℕ × ℕ → ℂ) (u : ℝ) :
    jetDysonSum N H u =
      1 + ∑ m ∈ Finset.Icc 1 N,
        ∑ β ∈ jetTupleFinset N m,
          (hProd H β * phiIterAux m (fun j ↦ eigenvalue (β j)) u) • adJetMuProd N β := by
  unfold jetDysonSum
  rfl

private lemma continuous_phiIterAux : ∀ (k : ℕ) (ξ : Fin k → ℂ), Continuous (phiIterAux k ξ)
  | 0, ξ => by
    have hfn : phiIterAux 0 ξ = fun _ ↦ 1 := funext fun _ ↦ phiIterAux_zero ξ _
    rw [hfn]
    exact continuous_const
  | k + 1, ξ => by
    have hfn : phiIterAux (k + 1) ξ = fun u ↦
        ∫ t in (0 : ℝ)..u, Complex.exp ((t : ℂ) * ξ (Fin.last k)) *
          phiIterAux k (Fin.init ξ) t := funext fun _ ↦ phiIterAux_succ ξ _
    rw [hfn]
    have hcont : Continuous fun t : ℝ ↦
        Complex.exp ((t : ℂ) * ξ (Fin.last k)) * phiIterAux k (Fin.init ξ) t :=
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
        (continuous_phiIterAux k (Fin.init ξ))
    exact intervalIntegral.continuous_primitive (fun a b ↦ hcont.intervalIntegrable a b) 0

private lemma hasDerivAt_phiIterAux_succ {k : ℕ} (ξ : Fin (k + 1) → ℂ) (u : ℝ) :
    HasDerivAt (phiIterAux (k + 1) ξ)
      (Complex.exp ((u : ℂ) * ξ (Fin.last k)) * phiIterAux k (Fin.init ξ) u) u := by
  let f : ℝ → ℂ := fun t ↦
    Complex.exp ((t : ℂ) * ξ (Fin.last k)) * phiIterAux k (Fin.init ξ) t
  have hf_cont : Continuous f :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
      (continuous_phiIterAux k (Fin.init ξ))
  have hfn : phiIterAux (k + 1) ξ = fun x ↦ ∫ t in (0 : ℝ)..x, f t :=
    funext fun x ↦ phiIterAux_succ ξ x
  rw [hfn]
  exact intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 u)
    (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt

section DysonNormed

open scoped Matrix.Norms.Operator

private lemma hasDerivAt_jetDysonSum_normed (N : ℕ) (H : ℕ × ℕ → ℂ) (u : ℝ) :
    HasDerivAt (jetDysonSum N H)
      (jetDysonSum N H u * (NormedSpace.exp ((u : ℂ) • adJet N H2) * adJet N (HStar H) *
        NormedSpace.exp ((-(u : ℂ)) • adJet N H2))) u := by
  let D : Matrix (JetIdx N) (JetIdx N) ℂ :=
    NormedSpace.exp ((u : ℂ) • adJet N H2) * adJet N (HStar H) *
      NormedSpace.exp ((-(u : ℂ)) • adJet N H2)
  have hD_eq : D = ∑ β ∈ jetPerturbFinset N,
      (H β * Complex.exp ((u : ℂ) * eigenvalue β)) • adJet N (mu β) := by
    simp only [D, adJet_HStar_eq_sum, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [exp_adJet_H2_conj_mu N β (u : ℂ), smul_smul]
  let T : ℕ → ℝ → Matrix (JetIdx N) (JetIdx N) ℂ := fun m x ↦
    ∑ β ∈ jetTupleFinset N m,
      (hProd H β * phiIterAux m (fun j ↦ eigenvalue (β j)) x) • adJetMuProd N β
  have hT_zero : T 0 u = 1 := by
    have huniv : jetTupleFinset N 0 = {Fin.elim0} := by
      ext β
      simp only [mem_jetTupleFinset_iff, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun j ↦ j.elim0, fun _ j ↦ j.elim0⟩
    simp [T, huniv]
  have hT_deriv : ∀ m : ℕ, HasDerivAt (T (m + 1)) (T m u * D) u := fun m ↦ by
    have hsum : HasDerivAt (fun x ↦ ∑ β ∈ jetTupleFinset N (m + 1),
        (hProd H β * phiIterAux (m + 1) (fun j ↦ eigenvalue (β j)) x) • adJetMuProd N β)
        (∑ β ∈ jetTupleFinset N (m + 1),
          (hProd H β * (Complex.exp ((u : ℂ) * eigenvalue (β (Fin.last m))) *
            phiIterAux m (fun j ↦ eigenvalue (Fin.init β j)) u)) • adJetMuProd N β) u := by
      refine HasDerivAt.fun_sum fun β _ ↦ ?_
      have hscalar : HasDerivAt (fun x : ℝ ↦
          hProd H β * phiIterAux (m + 1) (fun j ↦ eigenvalue (β j)) x)
          (hProd H β * (Complex.exp ((u : ℂ) * eigenvalue (β (Fin.last m))) *
            phiIterAux m (fun j ↦ eigenvalue (Fin.init β j)) u)) u :=
        (hasDerivAt_phiIterAux_succ (fun j ↦ eigenvalue (β j)) u).const_mul (hProd H β)
      exact hscalar.smul_const (adJetMuProd N β)
    refine hsum.congr_deriv ?_
    let sPair : Finset ((ℕ × ℕ) × (Fin m → ℕ × ℕ)) :=
      jetPerturbFinset N ×ˢ jetTupleFinset N m
    have hbij : ∑ β ∈ jetTupleFinset N (m + 1),
        (hProd H β * (Complex.exp ((u : ℂ) * eigenvalue (β (Fin.last m))) *
          phiIterAux m (fun j ↦ eigenvalue (Fin.init β j)) u)) • adJetMuProd N β =
        ∑ p ∈ sPair,
          ((hProd H p.2 * phiIterAux m (fun j ↦ eigenvalue (p.2 j)) u) • adJetMuProd N p.2) *
            ((H p.1 * Complex.exp ((u : ℂ) * eigenvalue p.1)) • adJet N (mu p.1)) := by
      refine Finset.sum_bij (fun β _ ↦ (β (Fin.last m), Fin.init β)) (fun β hβ ↦ ?_)
        (fun β₁ _ β₂ _ heq ↦ ?_) (fun p hp ↦ ?_) (fun β _ ↦ ?_)
      · rw [mem_jetTupleFinset_iff] at hβ
        exact Finset.mem_product.mpr
          ⟨hβ (Fin.last m), mem_jetTupleFinset_iff.mpr fun j ↦ hβ j.castSucc⟩
      · have hlast : β₁ (Fin.last m) = β₂ (Fin.last m) := congrArg Prod.fst heq
        have hinit : Fin.init β₁ = Fin.init β₂ := congrArg Prod.snd heq
        funext j
        refine Fin.lastCases hlast (fun i ↦ ?_) j
        exact congrFun hinit i
      · rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rw [mem_jetTupleFinset_iff] at hp2
        refine ⟨Fin.snoc p.2 p.1, mem_jetTupleFinset_iff.mpr ?_, ?_⟩
        · exact Fin.lastCases (by simpa using hp1) (fun i ↦ by simpa using hp2 i)
        · exact Prod.ext (by simp) (by simp)
      · rw [adJetMuProd_eq_init_mul_last, hProd_apply, Fin.prod_univ_castSucc, ← hProd_apply,
          smul_mul_smul_comm]
        congr 1
        simp only [Fin.init_def]
        ring
    rw [hbij, Finset.sum_product_right]
    dsimp only [T]
    rw [hD_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum]
  have hTN_zero : T N u * D = 0 := by
    dsimp only [T]
    rw [hD_eq, Finset.sum_mul]
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hsh : IsDegreeShifting (N + 1) (adJetMuProd N β * adJet N (mu α)) := by
      have hβ3 : IsHigherOrderTuple β :=
        isHigherOrderTuple_iff.mpr fun j ↦ (mem_jetPerturbFinset_iff.mp
          (mem_jetTupleFinset_iff.mp hβ j)).2
      have hα3 : 3 ≤ α.1 + α.2 := (mem_jetPerturbFinset_iff.mp hα).2
      exact isDegreeShifting_mul (isDegreeShifting_adJetMuProd N hβ3)
        (isDegreeShifting_adJet_mu N hα3)
    rw [smul_mul_smul_comm, eq_zero_of_isDegreeShifting_succ hsh, smul_zero]
  have hsum_deriv : HasDerivAt (fun x ↦ (1 : Matrix (JetIdx N) (JetIdx N) ℂ) +
      ∑ m ∈ Finset.Icc 1 N, T m x)
      (∑ m ∈ Finset.Icc 1 N, T (m - 1) u * D) u := by
    have hsum : HasDerivAt (fun x ↦ ∑ m ∈ Finset.Icc 1 N, T m x)
        (∑ m ∈ Finset.Icc 1 N, T (m - 1) u * D) u := by
      refine HasDerivAt.fun_sum fun m hm ↦ ?_
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := (Finset.mem_Icc.mp hm).1; lia⟩
      rw [Nat.add_sub_cancel]
      exact (hT_deriv k).congr_deriv rfl
    exact (hasDerivAt_const u (1 : Matrix (JetIdx N) (JetIdx N) ℂ)).fun_add hsum |>.congr_deriv
      (zero_add _)
  refine hsum_deriv.congr_deriv ?_
  have hshift : ∑ m ∈ Finset.Icc 1 N, T (m - 1) u * D =
      ∑ m ∈ Finset.range N, T m u * D := by
    refine Finset.sum_bij (fun m _ ↦ m - 1) (fun m hm ↦ ?_)
      (fun m₁ hm₁ m₂ hm₂ h ↦ ?_) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; lia
    · rw [Finset.mem_Icc] at hm₁ hm₂; lia
    · rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by lia, by lia⟩, by lia⟩
  rw [hshift]
  have hadd_zero : (∑ m ∈ Finset.range N, T m u * D) + T N u * D =
      ∑ m ∈ Finset.range (N + 1), T m u * D := (Finset.sum_range_succ _ N).symm
  rw [← add_zero (∑ m ∈ Finset.range N, T m u * D), ← hTN_zero, hadd_zero,
    Finset.sum_range_succ', hT_zero, one_mul]
  have hIcc : Finset.Icc 1 N = Finset.image (· + 1) (Finset.range N) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, hN⟩; exact ⟨m - 1, by lia, by lia⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨by lia, by lia⟩
  rw [jetDysonSum, hIcc, Finset.sum_image (fun _ _ _ _ h ↦ by lia), add_mul, one_mul]
  dsimp only [T]
  rw [← Finset.sum_mul, add_comm]

/-- Exact matrix-exponential identity
`jetDysonSum N H 1 = exp (adJet N H2 + adJet N (HStar H))` on `JetIdx N`. -/
theorem jetDysonSum_one_eq_exp (N : ℕ) (H : ℕ × ℕ → ℂ) :
    jetDysonSum N H 1 = NormedSpace.exp (adJet N H2 + adJet N (HStar H)) := by
  let A₀ : Matrix (JetIdx N) (JetIdx N) ℂ := adJet N H2
  let B : Matrix (JetIdx N) (JetIdx N) ℂ := adJet N (HStar H)
  let F : ℝ → Matrix (JetIdx N) (JetIdx N) ℂ := fun u ↦
    jetDysonSum N H u * NormedSpace.exp ((u : ℂ) • A₀) * NormedSpace.exp ((-(u : ℂ)) • (A₀ + B))
  have hF_deriv : ∀ u : ℝ, HasDerivAt F 0 u := fun u ↦ by
    have hZ := hasDerivAt_jetDysonSum_normed N H u
    have hE0 : HasDerivAt (fun x : ℝ ↦ NormedSpace.exp ((x : ℂ) • A₀))
        (NormedSpace.exp ((u : ℂ) • A₀) * A₀) u := by
      have h : HasDerivAt (fun x : ℝ ↦ NormedSpace.exp (x • A₀))
          (NormedSpace.exp (u • A₀) * A₀) u := hasDerivAt_exp_smul_const A₀ u
      have h' : HasDerivAt (fun x : ℝ ↦ NormedSpace.exp ((x : ℂ) • A₀))
          (NormedSpace.exp ((u : ℂ) • A₀) * A₀) u := by
        convert h using 1
      exact h'
    have hE1 : HasDerivAt (fun x : ℝ ↦ NormedSpace.exp ((-(x : ℂ)) • (A₀ + B)))
        (-(A₀ + B) * NormedSpace.exp ((-(u : ℂ)) • (A₀ + B))) u := by
      have h : HasDerivAt (fun x : ℝ ↦ NormedSpace.exp (x • (-(A₀ + B))))
          (-(A₀ + B) * NormedSpace.exp (u • (-(A₀ + B)))) u :=
        hasDerivAt_exp_smul_const' (-(A₀ + B)) u
      have hfn : ∀ x : ℝ, (-(x : ℂ)) • (A₀ + B) = x • (-(A₀ + B)) := fun x ↦ by
        ext i j
        simp only [Matrix.smul_apply, Matrix.neg_apply, Complex.real_smul, smul_eq_mul]
        ring
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
        rw [hfn x])).congr_deriv ?_
      rw [hfn u]
    have hZE := hZ.fun_mul hE0
    have hF' := hZE.fun_mul hE1
    refine hF'.congr_deriv ?_
    have hcancel : NormedSpace.exp ((-(u : ℂ)) • A₀) * NormedSpace.exp ((u : ℂ) • A₀) = 1 := by
      have hc : Commute ((-(u : ℂ)) • A₀) ((u : ℂ) • A₀) :=
        ((Commute.refl A₀).smul_left _).smul_right _
      rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul, neg_add_cancel, zero_smul,
        NormedSpace.exp_zero]
    have hterm : NormedSpace.exp ((u : ℂ) • A₀) * B * NormedSpace.exp ((-(u : ℂ)) • A₀) *
        NormedSpace.exp ((u : ℂ) • A₀) = NormedSpace.exp ((u : ℂ) • A₀) * B := by
      rw [mul_assoc (NormedSpace.exp ((u : ℂ) • A₀) * B), hcancel, mul_one]
    calc
      (jetDysonSum N H u * (NormedSpace.exp ((u : ℂ) • A₀) * B *
          NormedSpace.exp ((-(u : ℂ)) • A₀)) * NormedSpace.exp ((u : ℂ) • A₀) +
          jetDysonSum N H u * (NormedSpace.exp ((u : ℂ) • A₀) * A₀)) *
          NormedSpace.exp ((-(u : ℂ)) • (A₀ + B)) +
          jetDysonSum N H u * NormedSpace.exp ((u : ℂ) • A₀) *
            (-(A₀ + B) * NormedSpace.exp ((-(u : ℂ)) • (A₀ + B)))
        = (jetDysonSum N H u * (NormedSpace.exp ((u : ℂ) • A₀) * B *
            NormedSpace.exp ((-(u : ℂ)) • A₀) * NormedSpace.exp ((u : ℂ) • A₀)) +
            jetDysonSum N H u * (NormedSpace.exp ((u : ℂ) • A₀) * A₀)) *
            NormedSpace.exp ((-(u : ℂ)) • (A₀ + B)) +
            jetDysonSum N H u * NormedSpace.exp ((u : ℂ) • A₀) *
              (-(A₀ + B) * NormedSpace.exp ((-(u : ℂ)) • (A₀ + B))) := by
            simp only [mul_assoc]
      _ = (jetDysonSum N H u * (NormedSpace.exp ((u : ℂ) • A₀) * B) +
            jetDysonSum N H u * (NormedSpace.exp ((u : ℂ) • A₀) * A₀)) *
            NormedSpace.exp ((-(u : ℂ)) • (A₀ + B)) +
            jetDysonSum N H u * NormedSpace.exp ((u : ℂ) • A₀) *
              (-(A₀ + B) * NormedSpace.exp ((-(u : ℂ)) • (A₀ + B))) := by
            rw [hterm]
      _ = 0 := by noncomm_ring
  have hconst : F 1 = F 0 := is_const_of_deriv_eq_zero
    (fun x ↦ (hF_deriv x).differentiableAt) (fun x ↦ (hF_deriv x).deriv) 1 0
  have hF0 : F 0 = 1 := by
    simp only [F, Complex.ofReal_zero, neg_zero, zero_smul, NormedSpace.exp_zero, mul_one]
    simp only [jetDysonSum]
    suffices h0 : ∑ m ∈ Finset.Icc 1 N, ∑ β ∈ jetTupleFinset N m,
        (hProd H β * phiIterAux m (fun j ↦ eigenvalue (β j)) 0) • adJetMuProd N β = 0 by
      rw [h0, add_zero]
    refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun β _ ↦ ?_
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := (Finset.mem_Icc.mp hm).1; lia⟩
    have hphi0 : phiIterAux (k + 1) (fun j ↦ eigenvalue (β j)) 0 = 0 := by
      rw [phiIterAux_succ, intervalIntegral.integral_same]
    rw [hphi0, mul_zero, zero_smul]
  have hF1 : F 1 = jetDysonSum N H 1 * NormedSpace.exp (-(A₀ + B)) := by
    simp only [F, Complex.ofReal_one, one_smul, neg_one_smul, A₀, exp_adJet_H2_eq_one, mul_one]
  rw [hF0, hF1] at hconst
  have hmul := congrArg (· * NormedSpace.exp (A₀ + B)) hconst
  have hcancel1 : NormedSpace.exp (-(A₀ + B)) * NormedSpace.exp (A₀ + B) = 1 := by
    have hc : Commute (-(A₀ + B)) (A₀ + B) := (Commute.refl (A₀ + B)).neg_left
    rw [← Matrix.exp_add_of_commute _ _ hc, neg_add_cancel, NormedSpace.exp_zero]
  rw [mul_assoc, hcancel1, mul_one, one_mul] at hmul
  exact hmul

end DysonNormed

end Papers.arxiv_2112_15063
