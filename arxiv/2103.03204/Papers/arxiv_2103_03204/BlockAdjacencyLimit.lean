module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alicja Dembczak-Kołodziejczyk and Anna Lytova,
"On the empirical spectral distribution for certain models related to sample covariance matrices
with different correlations", arXiv:2103.03204 (v1), https://arxiv.org/abs/2103.03204. Original
paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_03204.BlockAdjacencyVariance
public import Papers.arxiv_2103_03204.SpectralConvergence

import Papers.arxiv_2103_03204.ResolventConcentration
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence

/-!
# Limiting Spectral Distribution for Sparse Block Adjacency Matrices (`arXiv:2103.03204v1`)

This module proves `Theorem 1.5` (`Eq. (1.3)`, `main.tex` lines 384–388 and 887–975):
in the joint regime `R r → ∞`, `D r → ∞`, `0 ≤ p r ≤ 1`, `(R r : ℝ) * p r / (D r : ℝ) → c`
(`0 ≤ c`), the empirical spectral measures of the sparse block adjacency matrices
`blockAdjacencyMatrix (ξ r · ω) (v r · ω)` converge weakly in probability to the
effective-medium law `effectiveMediumMeasure c`.

## Main declarations

* `Papers.«arxiv-2103.03204».tendstoWeaklyInProb_blockAdjacencyMatrix`: `Theorem 1.5`
  (weak convergence in probability of empirical spectral measures of sparse block adjacency
  matrices to `effectiveMediumMeasure c`).

## Source correspondence

* `main.tex` (`arXiv:2103.03204v1`): `Theorem 1.5`,
  `Eq. (1.3)`, `Eq. (4.8)`, `Eq. (4.9)`, `Eq. (4.10)`, `Eq. (4.13)`.

## Formalization notes

None.
-/

public section
noncomputable section

open Complex Filter Function Matrix MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2103_03204

section BlockAdjacencyLimit

private lemma trace_blockCrossCovℂ_self {R D : ℕ} (hD : 1 ≤ D) (q : Fin R) :
    (blockCrossCovℂ D q q).trace = 1 := by
  have hD_ne : ((D : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := trace_blockCrossCovℂ_mul_eq (R := R) (D := D) q q 1
  rw [Matrix.mul_one] at h1; rw [h1]; simp [hD_ne]

private lemma pairLeftBlock_bijective {R : ℕ} (q : Fin R) :
    Function.Bijective (fun x : {x : UpperPair R × Bool // pairLeftBlock x.1 x.2 = q} ↦
      (⟨pairRightBlock x.1.1 x.1.2, by
        rcases x with ⟨⟨⟨⟨i, j⟩, hij⟩, s⟩, hs⟩; cases s
        · simp only [pairLeftBlock_def, pairRightBlock_def, Bool.false_eq_true, ↓reduceIte] at hs ⊢
          subst hs; exact ne_of_lt hij
        · simp only [pairLeftBlock_def, pairRightBlock_def, ↓reduceIte] at hs ⊢
          subst hs; exact (ne_of_lt hij).symm⟩ : {k : Fin R // k ≠ q})) := by
  let inv : {k : Fin R // k ≠ q} → {x : UpperPair R × Bool // pairLeftBlock x.1 x.2 = q} :=
    fun k ↦ if hqk : q < k.1 then
      ⟨(⟨(q, k.1), hqk⟩, true), by simp only [pairLeftBlock_def, ↓reduceIte]⟩
    else ⟨(⟨(k.1, q), lt_of_le_of_ne (not_lt.mp hqk) k.2⟩, false), by
      simp only [pairLeftBlock_def, Bool.false_eq_true, ↓reduceIte]⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · rintro ⟨⟨⟨⟨i, j⟩, hij⟩, s⟩, hs⟩; cases s
    · simp only [pairLeftBlock_def, Bool.false_eq_true, ↓reduceIte] at hs; subst hs
      simp [inv, pairRightBlock_def, not_lt_of_gt hij]
    · simp only [pairLeftBlock_def, ↓reduceIte] at hs; subst hs
      simp [inv, pairRightBlock_def, hij]
  · rintro ⟨k, hk⟩; by_cases hqk : q < k <;> simp [inv, hqk, pairRightBlock_def]

private lemma sum_pairLeftBlock_eq {R : ℕ} (q : Fin R) (g : Fin R → ℂ) :
    (∑ a : UpperPair R, ∑ s : Bool, if pairLeftBlock a s = q then g (pairRightBlock a s) else 0) =
      ∑ k : Fin R, if k ≠ q then g k else 0 := by
  have hprod : (∑ a : UpperPair R, ∑ s : Bool,
      if pairLeftBlock a s = q then g (pairRightBlock a s) else 0) =
      ∑ x : UpperPair R × Bool,
        if pairLeftBlock x.1 x.2 = q then g (pairRightBlock x.1 x.2) else 0 :=
    (Fintype.sum_prod_type fun x : UpperPair R × Bool ↦
      if pairLeftBlock x.1 x.2 = q then g (pairRightBlock x.1 x.2) else 0).symm
  have hsub1 : (∑ x : {x : UpperPair R × Bool // pairLeftBlock x.1 x.2 = q},
      g (pairRightBlock x.1.1 x.1.2)) = ∑ x : UpperPair R × Bool,
        if pairLeftBlock x.1 x.2 = q then g (pairRightBlock x.1 x.2) else 0 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hsub2 : (∑ k : {k : Fin R // k ≠ q}, g k.1) = ∑ k : Fin R, if k ≠ q then g k else 0 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_bij (fun k _ ↦ k.1) (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hprod, ← hsub1, ← hsub2]
  exact Fintype.sum_bijective _ (pairLeftBlock_bijective q) _ _ (fun _ ↦ rfl)

private lemma sum_pairLeftBlock_one {R : ℕ} (hR : 1 ≤ R) (q : Fin R) :
    (∑ a : UpperPair R, ∑ s : Bool, if pairLeftBlock a s = q then (1 : ℂ) else 0) =
      (R : ℂ) - 1 := by
  rw [sum_pairLeftBlock_eq q (fun _ ↦ 1), ← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun k : Fin R ↦ k ≠ q) = Finset.univ.erase q := by ext k; simp
  rw [hfilt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ q),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hR, Nat.cast_one]

private lemma norm_one_sub_mul_ge_half {w₁ w₂ : ℂ} (hw₁ : ‖w₁‖ ≤ 1 / 4) (hw₂ : ‖w₂‖ ≤ 1 / 4) :
    1 / 2 ≤ ‖1 - w₁ * w₂‖ := by
  have hp : ‖w₁ * w₂‖ ≤ 1 / 16 := by rw [norm_mul]; nlinarith [norm_nonneg w₁, norm_nonneg w₂]
  have h1 := norm_sub_norm_le (1 : ℂ) (w₁ * w₂); rw [norm_one] at h1; linarith

private lemma norm_inv_one_sub_mul_sub_le {u₁ u₂ v₁ v₂ : ℂ}
    (hu₁ : ‖u₁‖ ≤ 1 / 4) (hu₂ : ‖u₂‖ ≤ 1 / 4) (hv₁ : ‖v₁‖ ≤ 1 / 4) (hv₂ : ‖v₂‖ ≤ 1 / 4) :
    ‖(1 - u₁ * u₂)⁻¹ - (1 - v₁ * v₂)⁻¹‖ ≤ ‖u₁ - v₁‖ + ‖u₂ - v₂‖ := by
  have hd1 := norm_one_sub_mul_ge_half hu₁ hu₂
  have hd2 := norm_one_sub_mul_ge_half hv₁ hv₂
  have hne1 : 1 - u₁ * u₂ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hne2 : 1 - v₁ * v₂ ≠ 0 := norm_pos_iff.mp (by linarith)
  have heq : (1 - u₁ * u₂)⁻¹ - (1 - v₁ * v₂)⁻¹ =
      ((u₁ - v₁) * u₂ + v₁ * (u₂ - v₂)) / ((1 - u₁ * u₂) * (1 - v₁ * v₂)) := by
    field_simp [hne1, hne2]; ring
  rw [heq, norm_div, norm_mul]
  have hnum : ‖(u₁ - v₁) * u₂ + v₁ * (u₂ - v₂)‖ ≤ (1 / 4) * (‖u₁ - v₁‖ + ‖u₂ - v₂‖) := by
    refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    nlinarith [norm_nonneg (u₁ - v₁), norm_nonneg (u₂ - v₂)]
  have hden : (1 / 4 : ℝ) ≤ ‖1 - u₁ * u₂‖ * ‖1 - v₁ * v₂‖ := by nlinarith
  exact (div_le_div₀ (by positivity) hnum (by norm_num) hden).trans_eq (by ring)

private lemma norm_one_add_div_det_sub_inv_le {m₁₂ m₁₁ m₂₂ : ℂ}
    (hm₁₂ : ‖m₁₂‖ ≤ 1 / 4) (hm₁₁ : ‖m₁₁‖ ≤ 1 / 4) (hm₂₂ : ‖m₂₂‖ ≤ 1 / 4) :
    ‖(1 + m₁₂) / ((1 + m₁₂) ^ 2 - m₂₂ * m₁₁) - (1 - m₁₁ * m₂₂)⁻¹‖ ≤ 16 * ‖m₁₂‖ := by
  have hd2 := norm_one_sub_mul_ge_half hm₁₁ hm₂₂
  have h1p : 3 / 4 ≤ ‖(1 : ℂ) + m₁₂‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-m₁₂)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this; linarith
  have hsq : 9 / 16 ≤ ‖((1 : ℂ) + m₁₂) ^ 2‖ := by rw [norm_pow]; nlinarith
  have hprod : ‖m₂₂ * m₁₁‖ ≤ 1 / 16 := by
    rw [norm_mul]; nlinarith [norm_nonneg m₂₂, norm_nonneg m₁₁]
  have hd1 : 1 / 4 ≤ ‖(1 + m₁₂) ^ 2 - m₂₂ * m₁₁‖ := by
    have := norm_sub_norm_le ((1 + m₁₂) ^ 2) (m₂₂ * m₁₁); linarith
  have hne1 : (1 + m₁₂) ^ 2 - m₂₂ * m₁₁ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hne2 : 1 - m₁₁ * m₂₂ ≠ 0 := norm_pos_iff.mp (by linarith)
  have heq : (1 + m₁₂) / ((1 + m₁₂) ^ 2 - m₂₂ * m₁₁) - (1 - m₁₁ * m₂₂)⁻¹ =
      (m₁₂ * (-1 - m₁₁ * m₂₂ - m₁₂)) / (((1 + m₁₂) ^ 2 - m₂₂ * m₁₁) * (1 - m₁₁ * m₂₂)) := by
    rw [mul_comm m₂₂ m₁₁] at hne1 ⊢; field_simp [hne1, hne2]; ring
  rw [heq, norm_div, norm_mul, norm_mul]
  have hfac : ‖(-1 : ℂ) - m₁₁ * m₂₂ - m₁₂‖ ≤ 2 := by
    have h1 := norm_sub_le ((-1 : ℂ) - m₁₁ * m₂₂) m₁₂
    have h2 := norm_sub_le (-1 : ℂ) (m₁₁ * m₂₂)
    rw [norm_neg, norm_one, norm_mul] at h2; nlinarith [norm_nonneg m₁₁, norm_nonneg m₂₂]
  have hnum : ‖m₁₂‖ * ‖(-1 : ℂ) - m₁₁ * m₂₂ - m₁₂‖ ≤ 2 * ‖m₁₂‖ := by nlinarith [norm_nonneg m₁₂]
  have hden : (1 / 8 : ℝ) ≤ ‖(1 + m₁₂) ^ 2 - m₂₂ * m₁₁‖ * ‖1 - m₁₁ * m₂₂‖ := by nlinarith
  exact (div_le_div₀ (by positivity) hnum (by norm_num) hden).trans_eq (by ring)

private lemma integral_norm_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℂ} (hX : MemLp X 2 P) :
    ∫ ω, ‖X ω‖ ∂P ≤ Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂P) := by
  let μ : ℝ := ∫ ω, ‖X ω‖ ∂P
  have hμ_nn : 0 ≤ μ := integral_nonneg fun _ ↦ norm_nonneg _
  have hX1 : Integrable (fun ω ↦ ‖X ω‖) P := (hX.integrable one_le_two).norm
  have hX2 := (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp hX
  have hnn : 0 ≤ ∫ ω, (‖X ω‖ - μ) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ ω, (‖X ω‖ - μ) ^ 2 ∂P = (∫ ω, ‖X ω‖ ^ 2 ∂P) - μ ^ 2 := by
    have hpt : (fun ω ↦ (‖X ω‖ - μ) ^ 2) = fun ω ↦ (‖X ω‖ ^ 2 - 2 * μ * ‖X ω‖) + μ ^ 2 :=
      funext fun _ ↦ by ring
    have h12 : Integrable (fun ω ↦ ‖X ω‖ ^ 2 - 2 * μ * ‖X ω‖) P := hX2.sub (hX1.const_mul (2 * μ))
    rw [hpt, integral_add h12 (integrable_const _),
      integral_sub hX2 (hX1.const_mul (2 * μ)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change (∫ ω, ‖X ω‖ ^ 2 ∂P) - 2 * μ * μ + μ ^ 2 = (∫ ω, ‖X ω‖ ^ 2 ∂P) - μ ^ 2; ring
  rw [hexp] at hnn; exact Real.le_sqrt_of_sq_le (by linarith)

private lemma norm_integral_quot_sub_div_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N A : Ω → ℂ}
    (hN_lp : MemLp N 2 P) (hA_lp : MemLp A 2 P)
    (hN_bdd : ∀ᵐ ω ∂P, ‖N ω‖ ≤ 2) (hA_bdd : ∀ᵐ ω ∂P, 1 / 2 ≤ ‖A ω‖)
    {mN mA : ℂ} (hmN : ‖mN‖ ≤ 2) (hmA : 1 / 8 ≤ ‖mA‖) :
    ‖∫ ω, N ω / A ω ∂P - mN / mA‖ ≤
      4 * Real.sqrt (∫ ω, ‖N ω - mN‖ ^ 2 ∂P) + 64 * Real.sqrt (∫ ω, ‖A ω - mA‖ ^ 2 ∂P) := by
  have hmA_ne : mA ≠ 0 := norm_pos_iff.mp (by linarith)
  have hint_q : Integrable (fun ω ↦ N ω / A ω) P := by
    refine (integrable_const (4 : ℝ)).mono'
      (hN_lp.aestronglyMeasurable.aemeasurable.div
        hA_lp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hN_bdd, hA_bdd] with ω hNω hAω
    rw [norm_div]
    exact (div_le_div₀ (by norm_num : (0 : ℝ) ≤ 2) hNω (by norm_num : (0 : ℝ) < 1 / 2) hAω).trans
      (by norm_num)
  have h1_int := ((hN_lp.sub (memLp_const mN)).integrable one_le_two).norm.const_mul 4
  have h2_int := ((hA_lp.sub (memLp_const mA)).integrable one_le_two).norm.const_mul 64
  rw [show mN / mA = ∫ _ : Ω, mN / mA ∂P by simp, ← integral_sub hint_q (integrable_const _)]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
    (hint_q.sub (integrable_const _)).norm (h1_int.add h2_int) ?_).trans ?_)
  · filter_upwards [hN_bdd, hA_bdd] with ω hNω hAω
    have hA_ne : A ω ≠ 0 := norm_pos_iff.mp (by linarith)
    have hsplit : N ω / A ω - mN / mA = (N ω - mN) / A ω + (mN * (mA - A ω)) / (A ω * mA) := by
      field_simp [hA_ne, hmA_ne]; ring
    simp only [Pi.sub_apply, Pi.add_apply]; rw [hsplit]; refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_div, norm_mul, norm_mul, norm_sub_rev mA (A ω)]
    have h1 : ‖N ω - mN‖ / ‖A ω‖ ≤ 4 * ‖N ω - mN‖ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg (N ω - mN)]
    have hden : 1 / 16 ≤ ‖A ω‖ * ‖mA‖ := by nlinarith
    have h2 : ‖mN‖ * ‖A ω - mA‖ / (‖A ω‖ * ‖mA‖) ≤ 64 * ‖A ω - mA‖ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg (A ω - mA)]
    linarith
  · simp only [Pi.add_apply]
    rw [integral_add h1_int h2_int, integral_const_mul, integral_const_mul]
    simp only [Pi.sub_apply]
    have h1 := integral_norm_le_sqrt_integral_sq (hN_lp.sub (memLp_const mN))
    have h2 := integral_norm_le_sqrt_integral_sq (hA_lp.sub (memLp_const mA))
    simp only [Pi.sub_apply] at h1 h2
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4))
      (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 64))

private lemma norm_integral_mul_sub_mul_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℂ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    {mX mY : ℂ} (hmX : ∫ ω, X ω ∂P = mX) (hmY : ∫ ω, Y ω ∂P = mY) {U : ℝ}
    (hvX : ∫ ω, ‖X ω - mX‖ ^ 2 ∂P ≤ U) (hvY : ∫ ω, ‖Y ω - mY‖ ^ 2 ∂P ≤ U) :
    ‖∫ ω, X ω * Y ω ∂P - mX * mY‖ ≤ U := by
  have hXm : MemLp (fun ω ↦ X ω - mX) 2 P := hX.sub (memLp_const mX)
  have hYm : MemLp (fun ω ↦ Y ω - mY) 2 P := hY.sub (memLp_const mY)
  have hid : ∫ ω, (X ω - mX) * (Y ω - mY) ∂P = ∫ ω, X ω * Y ω ∂P - mX * mY := by
    have hXY : Integrable (fun ω ↦ X ω * Y ω) P := hX.integrable_mul hY
    have hXmY : Integrable (fun ω ↦ X ω * mY) P := (hX.integrable one_le_two).mul_const mY
    have hmXY : Integrable (fun ω ↦ mX * Y ω) P := (hY.integrable one_le_two).const_mul mX
    have h12 : Integrable (fun ω ↦ X ω * Y ω - X ω * mY) P := hXY.sub hXmY
    have h123 : Integrable (fun ω ↦ (X ω * Y ω - X ω * mY) - mX * Y ω) P := h12.sub hmXY
    rw [show (fun ω ↦ (X ω - mX) * (Y ω - mY)) =
      fun ω ↦ ((X ω * Y ω - X ω * mY) - mX * Y ω) + mX * mY from funext fun _ ↦ by ring,
      integral_add h123 (integrable_const _), integral_sub h12 hmXY, integral_sub hXY hXmY,
      integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul, hmX, hmY]
    ring
  have hX2 := (memLp_two_iff_integrable_sq_norm hXm.aestronglyMeasurable).mp hXm
  have hY2 := (memLp_two_iff_integrable_sq_norm hYm.aestronglyMeasurable).mp hYm
  have hXYm : Integrable (fun ω ↦ ‖(X ω - mX) * (Y ω - mY)‖) P := (hXm.integrable_mul hYm).norm
  rw [← hid]; refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hXYm
    ((hX2.add hY2).const_mul (1 / 2 : ℝ)) (.of_forall fun ω ↦ ?_)).trans ?_)
  · simp only [Pi.add_apply]; rw [norm_mul]
    nlinarith [norm_nonneg (X ω - mX), norm_nonneg (Y ω - mY), sq_nonneg (‖X ω - mX‖ - ‖Y ω - mY‖)]
  · simp only [Pi.add_apply]; rw [integral_const_mul, integral_add hX2 hY2]; linarith

private lemma norm_integral_woodbury_pair_sub_inv_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {R D : ℕ} (hD : 1 ≤ D)
    {ξ : UpperPair R → Ω → ℝ} (hξ_meas : ∀ b, AEMeasurable (ξ b) P) (hiξ : iIndepFun ξ P)
    {v : UpperPair R → Ω → Fin D → ℝ} (hv_meas : ∀ b, AEMeasurable (v b) P) (hiv : iIndepFun v P)
    (hξv : IndepFun (fun ω b ↦ ξ b ω) (fun ω b ↦ v b ω) P)
    (a : UpperPair R) (s : Bool) (q₀ : Fin R) (hs : pairLeftBlock a s = q₀)
    {p C₀ C₁ η₁ ε V : ℝ} (hp0 : 0 ≤ p) (hC₀ : 0 ≤ C₀) (hC₀_le : C₀ ≤ C₁)
    (hη₁_4 : 4 ≤ η₁) (hη₁_C : 24 * C₁ ≤ η₁) (hε : 0 ≤ ε) (hV : 0 ≤ V)
    (hξ_bern : P (ξ a ⁻¹' {1}) = ENNReal.ofReal p ∧ ∀ᵐ ω ∂P, ξ a ω ∈ ({0, 1} : Set ℝ))
    (hv4 : MemLp (fun ω ↦ WithLp.toLp 2 (v a ω)) 4 P)
    (hv_iso : secondMomentMatrix P (v a) = (D : ℝ)⁻¹ • 1)
    (hv_bdd : ∀ᵐ ω ∂P, ‖WithLp.toLp 2 (v a ω)‖ ^ 2 ≤ C₀)
    (hvar_q : ∀ M : Matrix (Fin D) (Fin D) ℝ, ‖M‖ = 1 →
      variance (fun ω ↦ v a ω ⬝ᵥ (M *ᵥ v a ω)) P ≤ ε)
    {z : ℂ} (hz : η₁ ≤ z.im)
    (hV_tr : ∀ p' q' : Fin R,
      ∫ ω, ‖(blockCrossCovℂ D p' q' * ((blockAdjacencyMatrix (fun b ↦ ξ b ω)
        (fun b ↦ v b ω)).map Complex.ofReal - z • 1)⁻¹).trace -
        ∫ ω', (blockCrossCovℂ D p' q' * ((blockAdjacencyMatrix (fun b ↦ ξ b ω')
          (fun b ↦ v b ω')).map Complex.ofReal - z • 1)⁻¹).trace ∂P‖ ^ 2 ∂P ≤ V)
    (hU_small : 2 * (2 * ε + 2 * V + 2 * (C₁ / (D : ℝ)) ^ 2) ≤ 1 / 8) :
    let G : Ω → Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ := fun ω ↦
      ((blockAdjacencyMatrix (fun b ↦ ξ b ω) (fun b ↦ v b ω)).map Complex.ofReal - z • 1)⁻¹
    let i₁ := pairLeftBlock a s
    let i₂ := pairRightBlock a s
    let f₁ : ℂ := ∫ ω, (blockCrossCovℂ D i₁ i₁ * G ω).trace ∂P
    let f₂ : ℂ := ∫ ω, (blockCrossCovℂ D i₂ i₂ * G ω).trace ∂P
    let U : ℝ := 2 * ε + 2 * V + 2 * (C₁ / (D : ℝ)) ^ 2
    ‖∫ ω, (ξ a ω : ℂ) * (vecOfReal (blockUnitVec i₁ (v a ω)) ⬝ᵥ
          (G ω *ᵥ vecOfReal (blockUnitVec i₂ (v a ω)))) ∂P -
        (p : ℂ) * (1 - (1 - f₁ * f₂)⁻¹)‖ ≤
      p * ((4 * Real.sqrt U + 64 * Real.sqrt (40 * U) + 128 * U + 18 * (C₁ / (D : ℝ))) +
        16 * ‖∫ ω, (blockCrossCovℂ D i₂ q₀ * G ω).trace ∂P‖) := by
  intro G i₁ i₂ f₁ f₂ U
  have hz_pos : 0 < z.im := lt_of_lt_of_le (by norm_num) (hη₁_4.trans hz)
  have hη₁_pos : 0 < η₁ := lt_of_lt_of_le (by norm_num) hη₁_4
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have h6C₀ : 6 * C₀ ≤ z.im := by linarith
  let G₀ : Ω → Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ := fun ω ↦
    ((symmetricRankTwoSumErase (fun b ↦ ξ b ω)
      (fun b ↦ blockUnitVec b.1.1 (v b ω)) (fun b ↦ blockUnitVec b.1.2 (v b ω)) a).map
      Complex.ofReal - z • 1)⁻¹
  have hG_bdd (ω : Ω) : ‖G ω‖ ≤ η₁⁻¹ := by
    have hb := (isHermitian_blockAdjacencyMatrix (fun b ↦ ξ b ω)
      (fun b ↦ v b ω)).map_ofReal.l2_opNorm_inv_sub_smul_one_le hz_pos.ne'
    change ‖G ω‖ ≤ |z.im|⁻¹ at hb; rw [abs_of_pos hz_pos] at hb
    exact hb.trans (inv_anti₀ hη₁_pos hz)
  have hG₀_bdd (ω : Ω) : ‖G₀ ω‖ ≤ η₁⁻¹ := by
    have hb := (isHermitian_symmetricRankTwoSumErase (fun b ↦ ξ b ω)
      (fun b ↦ blockUnitVec b.1.1 (v b ω))
      (fun b ↦ blockUnitVec b.1.2 (v b ω)) a).map_ofReal.l2_opNorm_inv_sub_smul_one_le
      hz_pos.ne'
    change ‖G₀ ω‖ ≤ |z.im|⁻¹ at hb; rw [abs_of_pos hz_pos] at hb
    exact hb.trans (inv_anti₀ hη₁_pos hz)
  have hG_bdd4 (ω : Ω) : ‖G ω‖ ≤ 1 / 4 :=
    (hG_bdd ω).trans (by rw [inv_le_comm₀ hη₁_pos (by norm_num)]; linarith)
  have hG₀_bdd4 (ω : Ω) : ‖G₀ ω‖ ≤ 1 / 4 :=
    (hG₀_bdd ω).trans (by rw [inv_le_comm₀ hη₁_pos (by norm_num)]; linarith)
  have hG₀_meas : AEMeasurable G₀ P := aemeasurable_inv_blockAdjacencyErase hξ_meas hv_meas a z
  have hG₀_ind : IndepFun G₀ (v a) P := indepFun_eraseResolvent_self hξ_meas hiξ hv_meas hiv hξv a z
  let u₁ : Ω → Fin R × Fin D → ℝ := fun ω ↦ blockUnitVec i₁ (v a ω)
  let u₂ : Ω → Fin R × Fin D → ℝ := fun ω ↦ blockUnitVec i₂ (v a ω)
  let B₁₂ : Ω → ℂ := fun ω ↦ vecOfReal (u₁ ω) ⬝ᵥ (G₀ ω *ᵥ vecOfReal (u₂ ω))
  let B₁₁ : Ω → ℂ := fun ω ↦ vecOfReal (u₁ ω) ⬝ᵥ (G₀ ω *ᵥ vecOfReal (u₁ ω))
  let B₂₂ : Ω → ℂ := fun ω ↦ vecOfReal (u₂ ω) ⬝ᵥ (G₀ ω *ᵥ vecOfReal (u₂ ω))
  let A_a : Ω → ℂ := fun ω ↦ rankTwoDenom (G₀ ω) 1 (u₁ ω) (u₂ ω)
  have hB_meas (k₁ k₂ : Fin R) :=
    aemeasurable_dotProduct_mulVec_blockUnitVec k₁ k₂ (hv_meas a) hG₀_meas
  have hB_bdd (k₁ k₂ : Fin R) : ∀ᵐ ω ∂P,
      ‖vecOfReal (blockUnitVec k₁ (v a ω)) ⬝ᵥ
        (G₀ ω *ᵥ vecOfReal (blockUnitVec k₂ (v a ω)))‖ ≤ 1 / 4 := by
    filter_upwards [hv_bdd] with ω hvω
    have hb := norm_dotProduct_mulVec_vecOfReal_le (G₀ ω)
      (blockUnitVec k₁ (v a ω)) (blockUnitVec k₂ (v a ω))
    rw [norm_toLp_blockUnitVec, norm_toLp_blockUnitVec, mul_assoc, ← sq] at hb
    have h2 : η₁⁻¹ * C₁ ≤ 1 / 4 := by rw [inv_mul_eq_div, div_le_iff₀ hη₁_pos]; linarith
    exact (hb.trans (mul_le_mul (hG₀_bdd ω) (hvω.trans hC₀_le)
      (sq_nonneg _) (by positivity))).trans h2
  have hN_bdd : ∀ᵐ ω ∂P, ‖(1 : ℂ) + B₁₂ ω‖ ≤ 2 :=
    (hB_bdd i₁ i₂).mono fun ω hω ↦ (norm_add_le _ _).trans (by linarith [norm_one (α := ℂ)])
  have hA_lo : ∀ᵐ ω ∂P, 1 / 2 ≤ ‖A_a ω‖ := by
    filter_upwards [hv_bdd] with ω hvω
    have hS := isHermitian_symmetricRankTwoSumErase (fun b ↦ ξ b ω)
      (fun b ↦ blockUnitVec b.1.1 (v b ω)) (fun b ↦ blockUnitVec b.1.2 (v b ω)) a
    have hη' : 6 * |(1 : ℝ)| * C₀ ≤ |z.im| := by
      rw [abs_one, mul_one, abs_of_pos hz_pos]; exact h6C₀
    exact (IsHermitian.re_rankTwoDenom_ge_half hS (by simpa [u₁] using hvω)
      (by simpa [u₂] using hvω) hz_pos.ne' hη').trans
      ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hA_hi : ∀ᵐ ω ∂P, ‖A_a ω‖ ≤ 2 := by
    filter_upwards [hB_bdd i₁ i₂, hB_bdd i₁ i₁, hB_bdd i₂ i₂] with ω h12 h11 h22
    have hsplit : A_a ω = (1 + B₁₂ ω) ^ 2 - B₂₂ ω * B₁₁ ω := by
      dsimp only [A_a, B₁₂, B₁₁, B₂₂]; rw [rankTwoDenom_def]
      simp only [Complex.ofReal_one, one_mul, one_pow]
    rw [hsplit]
    have h1 : ‖(1 : ℂ) + B₁₂ ω‖ ≤ 5 / 4 :=
      (norm_add_le _ _).trans (by linarith [norm_one (α := ℂ)])
    refine (norm_sub_le _ _).trans ?_; rw [norm_pow, norm_mul]
    nlinarith [norm_nonneg (1 + B₁₂ ω), norm_nonneg (B₂₂ ω), norm_nonneg (B₁₁ ω)]
  have hnum_m : AEMeasurable (fun ω ↦ (1 : ℂ) + B₁₂ ω) P :=
    aemeasurable_const.add (hB_meas i₁ i₂)
  have hden_m : AEMeasurable A_a P := by
    have heq : A_a = fun ω ↦ ((1 : ℂ) + B₁₂ ω) ^ 2 - B₂₂ ω * B₁₁ ω := funext fun ω ↦ by
      dsimp only [A_a, B₁₂, B₁₁, B₂₂]; rw [rankTwoDenom_def]
      simp only [Complex.ofReal_one, one_mul, one_pow]
    rw [heq]; exact (hnum_m.pow_const 2).sub ((hB_meas i₂ i₂).mul (hB_meas i₁ i₁))
  have hwood_eq : ∫ ω, (ξ a ω : ℂ) * (vecOfReal (blockUnitVec i₁ (v a ω)) ⬝ᵥ
        (G ω *ᵥ vecOfReal (blockUnitVec i₂ (v a ω)))) ∂P =
      (p : ℂ) * (1 - ∫ ω, ((1 : ℂ) + B₁₂ ω) / A_a ω ∂P) := by
    let ψ : (Fin D → ℝ) × (∀ _ : {b : UpperPair R // b ≠ a}, ℝ × (Fin D → ℝ)) → ℂ :=
      fun pair ↦
        let M₀ := eraseResolventOfTuple a z pair.2
        1 - (1 + vecOfReal (blockUnitVec i₁ pair.1) ⬝ᵥ
            (M₀ *ᵥ vecOfReal (blockUnitVec i₂ pair.1))) /
          rankTwoDenom M₀ 1 (blockUnitVec i₁ pair.1) (blockUnitVec i₂ pair.1)
    have hψ_meas : Measurable ψ := by
      have hG₀_m : Measurable (fun pair :
          (Fin D → ℝ) × (∀ _ : {b : UpperPair R // b ≠ a}, ℝ × (Fin D → ℝ)) ↦
          eraseResolventOfTuple a z pair.2) :=
        (measurable_eraseResolventOfTuple (D := D) a z).comp measurable_snd
      have hbil (k₁ k₂ : Fin R) : Measurable (fun pair :
          (Fin D → ℝ) × (∀ _ : {b : UpperPair R // b ≠ a}, ℝ × (Fin D → ℝ)) ↦
          vecOfReal (blockUnitVec k₁ pair.1) ⬝ᵥ
            (eraseResolventOfTuple a z pair.2 *ᵥ vecOfReal (blockUnitVec k₂ pair.1))) := by
        simp only [dotProduct, Matrix.mulVec, vecOfReal_apply, blockUnitVec_apply,
          Finset.mul_sum]
        refine Finset.measurable_sum Finset.univ fun i _ ↦
          Finset.measurable_sum Finset.univ fun j _ ↦ ?_
        exact (Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul ((measurable_pi_apply i.2).comp measurable_fst))).mul
          (((Matrix.measurable_apply (i := i) (j := j)).comp hG₀_m).mul
            (Complex.continuous_ofReal.measurable.comp
              (measurable_const.mul ((measurable_pi_apply j.2).comp measurable_fst))))
      have hden : Measurable (fun pair :
          (Fin D → ℝ) × (∀ _ : {b : UpperPair R // b ≠ a}, ℝ × (Fin D → ℝ)) ↦
          rankTwoDenom (eraseResolventOfTuple a z pair.2) 1
            (blockUnitVec i₁ pair.1) (blockUnitVec i₂ pair.1)) := by
        have hr2 : ∀ (M₀ : Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ)
            (u w : Fin R × Fin D → ℝ),
            rankTwoDenom M₀ 1 u w =
              (1 + vecOfReal u ⬝ᵥ (M₀ *ᵥ vecOfReal w)) ^ 2 -
                (vecOfReal w ⬝ᵥ (M₀ *ᵥ vecOfReal w)) *
                  (vecOfReal u ⬝ᵥ (M₀ *ᵥ vecOfReal u)) := fun M₀ u w ↦ by
          rw [rankTwoDenom_def]; simp only [Complex.ofReal_one, one_mul, one_pow]
        simp_rw [hr2]
        exact ((measurable_const.add (hbil i₁ i₂)).pow_const 2).sub
          ((hbil i₂ i₂).mul (hbil i₁ i₁))
      exact measurable_const.sub ((measurable_const.add (hbil i₁ i₂)).div hden)
    have hae_wood : (fun ω ↦ (ξ a ω : ℂ) * (vecOfReal (blockUnitVec i₁ (v a ω)) ⬝ᵥ
          (G ω *ᵥ vecOfReal (blockUnitVec i₂ (v a ω))))) =ᵐ[P]
        fun ω ↦ (ξ a ω : ℂ) * ψ (v a ω, fun b ↦ (ξ b.1 ω, v b.1 ω)) := by
      filter_upwards [hv_bdd, hξ_bern.2, hA_lo] with ω hvω h01 hAω
      have hw1 := woodbury_blockAdjacency_bilinear (fun b ↦ ξ b ω) (fun b ↦ v b ω)
        a s hvω hz_pos.ne' h6C₀ h01 (blockUnitVec i₂ (v a ω))
      have hG₀T : (G₀ ω)ᵀ = G₀ ω := IsHermitian.transpose_inv_map_ofReal_sub_smul_one
        (isHermitian_symmetricRankTwoSumErase _ _ _ a) z
      have hw2 := woodburyNum_self_div_eq hG₀T (u₁ ω) (u₂ ω)
        (norm_pos_iff.mp (by linarith))
      rw [pairLeft_eq_blockUnitVec _ a s, pairRight_eq_blockUnitVec _ a s] at hw1
      change (ξ a ω : ℂ) * (vecOfReal (u₂ ω) ⬝ᵥ (G ω *ᵥ vecOfReal (u₁ ω))) =
        (ξ a ω : ℂ) * (woodburyNum (G₀ ω) (u₂ ω) (u₁ ω) (u₂ ω) /
          rankTwoDenom (G₀ ω) 1 (u₁ ω) (u₂ ω)) at hw1
      have hGT : (G ω)ᵀ = G ω := IsHermitian.transpose_inv_map_ofReal_sub_smul_one
        (isHermitian_blockAdjacencyMatrix (fun b ↦ ξ b ω) (fun b ↦ v b ω)) z
      rw [dotProduct_mulVec_vecOfReal_symm hGT] at hw1
      have hM₀ : eraseResolventOfTuple a z (fun b : {b : UpperPair R // b ≠ a} ↦
          (ξ b.1 ω, v b.1 ω)) = G₀ ω :=
        eraseResolventOfTuple_apply (fun b ↦ ξ b ω) (fun b ↦ v b ω) a z
      dsimp only [ψ]
      rw [hM₀]
      exact hw1.trans (congrArg ((ξ a ω : ℂ) * ·) hw2)
    have hψ_int : Integrable (fun ω ↦ ψ (v a ω, fun b ↦ (ξ b.1 ω, v b.1 ω))) P := by
      refine (integrable_const (5 : ℝ)).mono' (hψ_meas.comp_aemeasurable
        ((hv_meas a).prodMk (aemeasurable_pi_iff.2 fun b ↦
          (hξ_meas b.1).prodMk (hv_meas b.1)))).aestronglyMeasurable ?_
      filter_upwards [hN_bdd, hA_lo] with ω hNω hAω
      have heq : ψ (v a ω, fun b ↦ (ξ b.1 ω, v b.1 ω)) = 1 - ((1 : ℂ) + B₁₂ ω) / A_a ω := by
        dsimp only [ψ, B₁₂, A_a, u₁, u₂, G₀]
        rw [eraseResolventOfTuple_apply (fun b ↦ ξ b ω) (fun b ↦ v b ω) a z]
      rw [heq]; refine (norm_sub_le _ _).trans ?_; rw [norm_one, norm_div]
      have hq : ‖(1 : ℂ) + B₁₂ ω‖ / ‖A_a ω‖ ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have hsub_int : ∫ ω, ψ (v a ω, fun b ↦ (ξ b.1 ω, v b.1 ω)) ∂P =
        1 - ∫ ω, ((1 : ℂ) + B₁₂ ω) / A_a ω ∂P := by
      have heq : (fun ω ↦ ψ (v a ω, fun b ↦ (ξ b.1 ω, v b.1 ω))) =
          fun ω ↦ 1 - ((1 : ℂ) + B₁₂ ω) / A_a ω := funext fun ω ↦ by
        dsimp only [ψ, B₁₂, A_a, u₁, u₂, G₀]
        rw [eraseResolventOfTuple_apply (fun b ↦ ξ b ω) (fun b ↦ v b ω) a z]
      have hq_int : Integrable (fun ω ↦ ((1 : ℂ) + B₁₂ ω) / A_a ω) P := by
        refine (integrable_const (4 : ℝ)).mono' (hnum_m.div hden_m).aestronglyMeasurable ?_
        filter_upwards [hN_bdd, hA_lo] with ω hNω hAω
        rw [norm_div, div_le_iff₀ (by linarith)]; linarith
      rw [heq, integral_sub (integrable_const 1) hq_int, integral_const, probReal_univ, one_smul]
    rw [integral_congr_ae hae_wood,
      integral_xi_mul_of_indep_erase hξ_meas hiξ hv_meas hiv hξv a hp0 hξ_bern hψ_meas hψ_int,
      hsub_int]
  let m₁₂ : ℂ := ∫ ω, (blockCrossCovℂ D i₂ i₁ * G₀ ω).trace ∂P
  let m₁₁ : ℂ := ∫ ω, (blockCrossCovℂ D i₁ i₁ * G₀ ω).trace ∂P
  let m₂₂ : ℂ := ∫ ω, (blockCrossCovℂ D i₂ i₂ * G₀ ω).trace ∂P
  have hm_bdd (p' q' : Fin R) : ‖∫ ω, (blockCrossCovℂ D p' q' * G₀ ω).trace ∂P‖ ≤ 1 / 4 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi := ((blockTrace_memLp hD p' q' hG₀_meas hG₀_bdd4).integrable one_le_two).norm
    exact (integral_mono_ae hi (integrable_const _) (.of_forall fun ω ↦
      (norm_trace_blockCrossCovℂ_mul_le hD p' q' (G₀ ω)).trans (hG₀_bdd4 ω))).trans_eq (by simp)
  have htr_pt_diff (p' q' : Fin R) : ∀ᵐ ω ∂P,
      ‖(blockCrossCovℂ D p' q' * G ω).trace - (blockCrossCovℂ D p' q' * G₀ ω).trace‖ ≤
        (1 / 2) * (C₁ / (D : ℝ)) := by
    filter_upwards [hv_bdd, hξ_bern.2] with ω hvω h01
    have hξle : |ξ a ω| ≤ 1 := by
      rcases mem_insert_iff.mp h01 with h0 | h1
      · simp [h0]
      · have h1' : ξ a ω = 1 := mem_singleton_iff.mp h1; simp [h1']
    have h1 := norm_trace_blockCrossCovℂ_mul_resolvent_sub_erase_le hD p' q'
      (fun b ↦ ξ b ω) (fun b ↦ v b ω) a hvω hz_pos.ne'
    have hnum : 2 * |ξ a ω| * C₀ ≤ 8 * C₁ := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξle zero_le_two) hC₀; linarith
    have hden : (D : ℝ) * 16 ≤ (D : ℝ) * z.im ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) hD_pos.le
    simpa only [G, G₀, ← Matrix.trace_sub, ← Matrix.mul_sub] using
      h1.trans ((div_le_div₀ (mul_nonneg (by norm_num) (hC₀.trans hC₀_le))
        hnum (by positivity) hden).trans_eq (by ring))
  have hm_diff_half (p' q' : Fin R) :
      ‖∫ ω, (blockCrossCovℂ D p' q' * G ω).trace ∂P -
        ∫ ω, (blockCrossCovℂ D p' q' * G₀ ω).trace ∂P‖ ≤ (1 / 2) * (C₁ / (D : ℝ)) := by
    have hZ := (blockTrace_memLp hD p' q'
      (aemeasurable_inv_blockAdjacency hξ_meas hv_meas z) hG_bdd4).integrable one_le_two
    have hZ₀ := (blockTrace_memLp hD p' q' hG₀_meas hG₀_bdd4).integrable one_le_two
    rw [← integral_sub hZ hZ₀]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae (hZ.sub hZ₀).norm
        (integrable_const _) (htr_pt_diff p' q')).trans_eq (by simp))
  have hm_diff (p' q' : Fin R) :
      ‖∫ ω, (blockCrossCovℂ D p' q' * G ω).trace ∂P -
        ∫ ω, (blockCrossCovℂ D p' q' * G₀ ω).trace ∂P‖ ≤ C₁ / (D : ℝ) := by
    have hC₁_nn : 0 ≤ C₁ / (D : ℝ) := div_nonneg (hC₀.trans hC₀_le) hD_pos.le
    linarith [hm_diff_half p' q']
  have hB_var (k₁ k₂ : Fin R) :
      ∫ ω, vecOfReal (blockUnitVec k₁ (v a ω)) ⬝ᵥ
          (G₀ ω *ᵥ vecOfReal (blockUnitVec k₂ (v a ω))) ∂P =
        ∫ ω, (blockCrossCovℂ D k₂ k₁ * G₀ ω).trace ∂P ∧
      ∫ ω, ‖vecOfReal (blockUnitVec k₁ (v a ω)) ⬝ᵥ
          (G₀ ω *ᵥ vecOfReal (blockUnitVec k₂ (v a ω))) -
          ∫ ω', (blockCrossCovℂ D k₂ k₁ * G₀ ω').trace ∂P‖ ^ 2 ∂P ≤ U := by
    have hst := blockUnitVec_bilinear_mean_and_var hD k₁ k₂ hv4 hv_iso hε hvar_q
      hG₀_meas hη₁_pos hG₀_bdd hG₀_ind
    refine ⟨hst.1, hst.2.trans ?_⟩
    have hZ_lp : MemLp (fun ω ↦ (blockCrossCovℂ D k₂ k₁ * G ω).trace) 2 P :=
      blockTrace_memLp hD k₂ k₁ (aemeasurable_inv_blockAdjacency hξ_meas hv_meas z) hG_bdd4
    have hZ₀_lp := blockTrace_memLp hD k₂ k₁ hG₀_meas hG₀_bdd4
    have hrew : (fun ω ↦ (blockCrossCovℂ D k₂ k₁ * G₀ ω).trace -
          ∫ ω', (blockCrossCovℂ D k₂ k₁ * G₀ ω').trace ∂P) =
        fun ω ↦ ((blockCrossCovℂ D k₂ k₁ * G ω).trace -
            ∫ ω', (blockCrossCovℂ D k₂ k₁ * G ω').trace ∂P) +
          (((blockCrossCovℂ D k₂ k₁ * G₀ ω).trace - (blockCrossCovℂ D k₂ k₁ * G ω).trace) +
            (∫ ω', (blockCrossCovℂ D k₂ k₁ * G ω').trace ∂P -
              ∫ ω', (blockCrossCovℂ D k₂ k₁ * G₀ ω').trace ∂P)) := funext fun _ ↦ by ring
    have hrem_lp := (hZ₀_lp.sub hZ_lp).add (memLp_const
      (∫ ω', (blockCrossCovℂ D k₂ k₁ * G ω').trace ∂P -
        ∫ ω', (blockCrossCovℂ D k₂ k₁ * G₀ ω').trace ∂P))
    have hrem_sq : ∫ ω, ‖((blockCrossCovℂ D k₂ k₁ * G₀ ω).trace -
          (blockCrossCovℂ D k₂ k₁ * G ω).trace) +
          (∫ ω', (blockCrossCovℂ D k₂ k₁ * G ω').trace ∂P -
            ∫ ω', (blockCrossCovℂ D k₂ k₁ * G₀ ω').trace ∂P)‖ ^ 2 ∂P ≤ (C₁ / (D : ℝ)) ^ 2 := by
      have hi := (memLp_two_iff_integrable_sq_norm hrem_lp.aestronglyMeasurable).mp hrem_lp
      refine (integral_mono_ae hi (integrable_const ((C₁ / (D : ℝ)) ^ 2))
        ((htr_pt_diff k₂ k₁).mono fun ω hω ↦ ?_)).trans_eq (by simp)
      simp only [Pi.add_apply, Pi.sub_apply]; rw [norm_sub_rev] at hω
      have htri := norm_add_le ((blockCrossCovℂ D k₂ k₁ * G₀ ω).trace -
          (blockCrossCovℂ D k₂ k₁ * G ω).trace)
        (∫ ω', (blockCrossCovℂ D k₂ k₁ * G ω').trace ∂P -
          ∫ ω', (blockCrossCovℂ D k₂ k₁ * G₀ ω').trace ∂P)
      have hb : ‖(blockCrossCovℂ D k₂ k₁ * G₀ ω).trace - (blockCrossCovℂ D k₂ k₁ * G ω).trace +
          (∫ ω', (blockCrossCovℂ D k₂ k₁ * G ω').trace ∂P -
            ∫ ω', (blockCrossCovℂ D k₂ k₁ * G₀ ω').trace ∂P)‖ ≤ C₁ / (D : ℝ) :=
        htri.trans (by linarith [hm_diff_half k₂ k₁])
      exact pow_le_pow_left₀ (norm_nonneg _) hb 2
    have htr_sub := integral_norm_add_sq_le_two_mul
      (hZ_lp.sub (memLp_const (∫ ω', (blockCrossCovℂ D k₂ k₁ * G ω').trace ∂P))) hrem_lp
    have heq_int := integral_congr_ae (μ := P) (.of_forall fun ω ↦
      congr_arg (fun z' : ℂ ↦ ‖z'‖ ^ 2) (congr_fun hrew ω))
    rw [heq_int]
    simp only [Pi.add_apply, Pi.sub_apply] at htr_sub
    have hη_sq : η₁⁻¹ ^ 2 ≤ 1 := by
      have : η₁⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith); nlinarith [inv_nonneg.mpr hη₁_pos.le]
    have h2ε : 2 * ε * η₁⁻¹ ^ 2 ≤ 2 * ε := mul_le_of_le_one_right (by linarith) hη_sq
    have hV' : ∫ ω, ‖(blockCrossCovℂ D k₂ k₁ * G ω).trace -
        ∫ ω', (blockCrossCovℂ D k₂ k₁ * G ω').trace ∂P‖ ^ 2 ∂P ≤ V := hV_tr k₂ k₁
    dsimp only [U]; linarith
  have h12 := hB_var i₁ i₂; have h11 := hB_var i₁ i₁; have h22 := hB_var i₂ i₂
  have hB12_lp : MemLp B₁₂ 2 P :=
    MemLp.of_bound (hB_meas i₁ i₂).aestronglyMeasurable (1 / 4) (hB_bdd i₁ i₂)
  have hB11_lp : MemLp B₁₁ 2 P :=
    MemLp.of_bound (hB_meas i₁ i₁).aestronglyMeasurable (1 / 4) (hB_bdd i₁ i₁)
  have hB22_lp : MemLp B₂₂ 2 P :=
    MemLp.of_bound (hB_meas i₂ i₂).aestronglyMeasurable (1 / 4) (hB_bdd i₂ i₂)
  have h1B12_lp : MemLp (fun ω ↦ (1 : ℂ) + B₁₂ ω) 2 P := (memLp_const 1).add hB12_lp
  have hA_lp : MemLp A_a 2 P := MemLp.of_bound hden_m.aestronglyMeasurable 2 hA_hi
  have hm1 : ∫ ω', (1 : ℂ) + B₁₂ ω' ∂P = 1 + m₁₂ := by
    rw [integral_add (integrable_const 1) (hB12_lp.integrable one_le_two), integral_const,
      probReal_univ, one_smul, h12.1]
  have h1B12_var : ∫ ω, ‖((1 : ℂ) + B₁₂ ω) - (1 + m₁₂)‖ ^ 2 ∂P ≤ U := by
    simp_rw [show ∀ ω, ‖((1 : ℂ) + B₁₂ ω) - (1 + m₁₂)‖ ^ 2 = ‖B₁₂ ω - m₁₂‖ ^ 2 from
      fun _ ↦ by congr 2; ring]; exact h12.2
  have hA_eq : A_a = fun ω ↦ ((1 : ℂ) + B₁₂ ω) * ((1 : ℂ) + B₁₂ ω) - B₂₂ ω * B₁₁ ω :=
    funext fun ω ↦ by
      dsimp only [A_a, B₁₂, B₁₁, B₂₂]; rw [rankTwoDenom_def]
      simp only [Complex.ofReal_one, one_mul, one_pow]; ring
  let mp₁ : ℂ := ∫ ω', ((1 : ℂ) + B₁₂ ω') * ((1 : ℂ) + B₁₂ ω') ∂P
  let mp₂ : ℂ := ∫ ω', B₂₂ ω' * B₁₁ ω' ∂P
  have hp1_lp : MemLp (fun ω ↦ ((1 : ℂ) + B₁₂ ω) * ((1 : ℂ) + B₁₂ ω)) 2 P :=
    MemLp.of_bound (hnum_m.mul hnum_m).aestronglyMeasurable 4
      (hN_bdd.mono fun ω hω ↦ by rw [norm_mul]; nlinarith [norm_nonneg ((1 : ℂ) + B₁₂ ω)])
  have hp2_lp : MemLp (fun ω ↦ B₂₂ ω * B₁₁ ω) 2 P :=
    MemLp.of_bound (((hB_meas i₂ i₂).mul (hB_meas i₁ i₁)).aestronglyMeasurable) 1
      ((hB_bdd i₂ i₂).and (hB_bdd i₁ i₁) |>.mono fun ω ⟨h2, h1⟩ ↦ by
        rw [norm_mul]; nlinarith [norm_nonneg (B₂₂ ω), norm_nonneg (B₁₁ ω)])
  have hint_diff : ∫ ω', A_a ω' ∂P = mp₁ - mp₂ := by
    rw [hA_eq, integral_sub (hp1_lp.integrable one_le_two) (hp2_lp.integrable one_le_two)]
  have hU_nn : 0 ≤ U := by dsimp only [U]; positivity
  have hA_var : ∫ ω, ‖A_a ω - ∫ ω', A_a ω' ∂P‖ ^ 2 ∂P ≤ 40 * U := by
    have hsq_v := integral_norm_mul_sub_mean_sq_le h1B12_lp h1B12_lp hN_bdd hN_bdd
    rw [hm1] at hsq_v
    have hpr_v := integral_norm_mul_sub_mean_sq_le hB22_lp hB11_lp (hB_bdd i₂ i₂) (hB_bdd i₁ i₁)
    rw [h22.1, h11.1] at hpr_v
    have hp1_c : MemLp (fun ω ↦ ((1 : ℂ) + B₁₂ ω) * ((1 : ℂ) + B₁₂ ω) - mp₁) 2 P :=
      hp1_lp.sub (memLp_const mp₁)
    have hp2_c : MemLp (fun ω ↦ B₂₂ ω * B₁₁ ω - mp₂) 2 P := hp2_lp.sub (memLp_const mp₂)
    have hpt (ω : Ω) : A_a ω - ∫ ω', A_a ω' ∂P =
        (((1 : ℂ) + B₁₂ ω) * ((1 : ℂ) + B₁₂ ω) - mp₁) - (B₂₂ ω * B₁₁ ω - mp₂) := by
      rw [hint_diff, hA_eq]; ring
    simp_rw [hpt]
    have hsub2 := integral_norm_sub_sq_le_two_mul hp1_c hp2_c
    dsimp only [mp₁, mp₂] at hsub2 ⊢
    linarith [h1B12_var, h11.2, h22.2]
  let mA : ℂ := ∫ ω, A_a ω ∂P
  let det_m : ℂ := (1 + m₁₂) ^ 2 - m₂₂ * m₁₁
  have hmA_diff : ‖mA - det_m‖ ≤ 2 * U := by
    have hc1 := norm_integral_mul_sub_mul_integral_le
      (mX := 1 + m₁₂) (mY := 1 + m₁₂) h1B12_lp h1B12_lp hm1 hm1 h1B12_var h1B12_var
    have hc2 := norm_integral_mul_sub_mul_integral_le
      (mX := m₂₂) (mY := m₁₁) hB22_lp hB11_lp h22.1 h11.1 h22.2 h11.2
    have hsplit : mA - det_m = (mp₁ - (1 + m₁₂) * (1 + m₁₂)) - (mp₂ - m₂₂ * m₁₁) := by
      dsimp only [mA, det_m]; rw [hint_diff]; ring
    rw [hsplit]; dsimp only [mp₁, mp₂]; exact (norm_sub_le _ _).trans (by linarith)
  have hdet_lo : 1 / 4 ≤ ‖det_m‖ := by
    have h1p : 3 / 4 ≤ ‖(1 : ℂ) + m₁₂‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-m₁₂); rw [norm_one, norm_neg, sub_neg_eq_add] at this
      linarith [hm_bdd i₂ i₁]
    have hsq : 9 / 16 ≤ ‖((1 : ℂ) + m₁₂) ^ 2‖ := by rw [norm_pow]; nlinarith
    have hprod : ‖m₂₂ * m₁₁‖ ≤ 1 / 16 := by
      rw [norm_mul]; nlinarith [norm_nonneg m₂₂, norm_nonneg m₁₁, hm_bdd i₂ i₂, hm_bdd i₁ i₁]
    dsimp only [det_m]; have := norm_sub_norm_le ((1 + m₁₂) ^ 2) (m₂₂ * m₁₁); linarith
  have hmA_lo : 1 / 8 ≤ ‖mA‖ := by
    have htri := norm_sub_norm_le det_m (det_m - mA)
    rw [sub_sub_cancel, norm_sub_rev det_m mA] at htri; linarith [hU_small]
  have hmN_bdd : ‖(1 : ℂ) + m₁₂‖ ≤ 2 :=
    (norm_add_le _ _).trans (by linarith [norm_one (α := ℂ), hm_bdd i₂ i₁])
  have hstepA : ‖∫ ω, ((1 : ℂ) + B₁₂ ω) / A_a ω ∂P - ((1 : ℂ) + m₁₂) / mA‖ ≤
      4 * Real.sqrt U + 64 * Real.sqrt (40 * U) := by
    have h1 := norm_integral_quot_sub_div_le h1B12_lp hA_lp hN_bdd hA_lo hmN_bdd hmA_lo
    have := Real.sqrt_le_sqrt h1B12_var; have := Real.sqrt_le_sqrt hA_var; linarith
  have hstepB : ‖((1 : ℂ) + m₁₂) / mA - ((1 : ℂ) + m₁₂) / det_m‖ ≤ 128 * U := by
    have hmA_ne : mA ≠ 0 := norm_pos_iff.mp (by linarith)
    have hdet_ne : det_m ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [show ((1 : ℂ) + m₁₂) / mA - ((1 : ℂ) + m₁₂) / det_m =
        ((1 + m₁₂) * (det_m - mA)) / (mA * det_m) by field_simp [hmA_ne, hdet_ne],
      norm_div, norm_mul, norm_mul, norm_sub_rev]
    have hnum : ‖(1 : ℂ) + m₁₂‖ * ‖mA - det_m‖ ≤ 4 * U := by nlinarith [norm_nonneg ((1 : ℂ) + m₁₂)]
    exact (div_le_div₀ (mul_nonneg (by norm_num) hU_nn)
      hnum (by norm_num : (0 : ℝ) < (1 / 8) * (1 / 4)) (by nlinarith)).trans_eq (by ring)
  have hstepC : ‖((1 : ℂ) + m₁₂) / det_m - (1 - m₁₁ * m₂₂)⁻¹‖ ≤
      16 * ‖∫ ω, (blockCrossCovℂ D i₂ q₀ * G ω).trace ∂P‖ + 16 * (C₁ / (D : ℝ)) := by
    have h1 := norm_one_add_div_det_sub_inv_le (hm_bdd i₂ i₁) (hm_bdd i₁ i₁) (hm_bdd i₂ i₂)
    have htri := norm_sub_norm_le m₁₂ (∫ ω, (blockCrossCovℂ D i₂ i₁ * G ω).trace ∂P)
    have hq₀ := congrArg (fun M ↦ ‖∫ ω, (M * G ω).trace ∂P‖) (congrArg (blockCrossCovℂ D i₂) hs)
    have hd := hm_diff i₂ i₁; rw [norm_sub_rev] at hd; dsimp only [m₁₂] at htri; linarith
  have hf_bdd (q : Fin R) : ‖∫ ω, (blockCrossCovℂ D q q * G ω).trace ∂P‖ ≤ 1 / 4 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi := ((blockTrace_memLp hD q q
      (aemeasurable_inv_blockAdjacency hξ_meas hv_meas z) hG_bdd4).integrable one_le_two).norm
    exact (integral_mono_ae hi (integrable_const _) (.of_forall fun ω ↦
      (norm_trace_blockCrossCovℂ_mul_le hD q q (G ω)).trans (hG_bdd4 ω))).trans_eq (by simp)
  have hstepD : ‖(1 - m₁₁ * m₂₂)⁻¹ - (1 - f₁ * f₂)⁻¹‖ ≤ 2 * (C₁ / (D : ℝ)) := by
    have h1 := norm_inv_one_sub_mul_sub_le (hm_bdd i₁ i₁) (hm_bdd i₂ i₂) (hf_bdd i₁) (hf_bdd i₂)
    have hd1 := hm_diff i₁ i₁; have hd2 := hm_diff i₂ i₂; rw [norm_sub_rev] at hd1 hd2; linarith
  have hquot_tot : ‖∫ ω, ((1 : ℂ) + B₁₂ ω) / A_a ω ∂P - (1 - f₁ * f₂)⁻¹‖ ≤
      (4 * Real.sqrt U + 64 * Real.sqrt (40 * U) + 128 * U + 18 * (C₁ / (D : ℝ))) +
        16 * ‖∫ ω, (blockCrossCovℂ D i₂ q₀ * G ω).trace ∂P‖ := by
    have h1 := norm_add_le (∫ ω, ((1 : ℂ) + B₁₂ ω) / A_a ω ∂P - ((1 : ℂ) + m₁₂) / mA)
      (((1 : ℂ) + m₁₂) / mA - ((1 : ℂ) + m₁₂) / det_m)
    have h2 := norm_add_le (∫ ω, ((1 : ℂ) + B₁₂ ω) / A_a ω ∂P - ((1 : ℂ) + m₁₂) / det_m)
      (((1 : ℂ) + m₁₂) / det_m - (1 - m₁₁ * m₂₂)⁻¹)
    have h3 := norm_add_le (∫ ω, ((1 : ℂ) + B₁₂ ω) / A_a ω ∂P - (1 - m₁₁ * m₂₂)⁻¹)
      ((1 - m₁₁ * m₂₂)⁻¹ - (1 - f₁ * f₂)⁻¹)
    rw [sub_add_sub_cancel] at h1 h2 h3; linarith
  rw [hwood_eq, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp0,
    show (1 - ∫ ω, ((1 : ℂ) + B₁₂ ω) / A_a ω ∂P) - (1 - (1 - f₁ * f₂)⁻¹) =
      -(∫ ω, ((1 : ℂ) + B₁₂ ω) / A_a ω ∂P - (1 - f₁ * f₂)⁻¹) by ring, norm_neg]
  exact mul_le_mul_of_nonneg_left hquot_tot hp0

private lemma tendsto_variance_resolventTransform_blockAdjacencyMatrix {Ω : ℕ → Type*}
    [∀ r, MeasurableSpace (Ω r)] {P : ∀ r, Measure (Ω r)} [∀ r, IsProbabilityMeasure (P r)]
    {R D : ℕ → ℕ} (hD : Tendsto D atTop atTop) (hR_pos : ∀ r, 1 ≤ R r) (hD_pos : ∀ r, 1 ≤ D r)
    {p : ℕ → ℝ} (hp0 : ∀ r, 0 ≤ p r)
    {c : ℝ} (hc_lim : Tendsto (fun r ↦ (R r : ℝ) * p r / (D r : ℝ)) atTop (𝓝 c))
    {ξ : ∀ r, UpperPair (R r) → Ω r → ℝ} (hξ_meas : ∀ r q, AEMeasurable (ξ r q) (P r))
    (hiξ : ∀ r, iIndepFun (ξ r) (P r)) (hξ_bern : ∀ r (q : UpperPair (R r)),
      P r (ξ r q ⁻¹' {1}) = ENNReal.ofReal (p r) ∧ ∀ᵐ ω ∂(P r), ξ r q ω ∈ ({0, 1} : Set ℝ))
    {v : ∀ r, UpperPair (R r) → Ω r → Fin (D r) → ℝ} (hv_meas : ∀ r q, AEMeasurable (v r q) (P r))
    (hiv_ind : ∀ r, iIndepFun (v r) (P r))
    (hξv : ∀ r, IndepFun (fun ω q ↦ ξ r q ω) (fun ω q ↦ v r q ω) (P r))
    {C₁ : ℝ} (hC₁_bdd : ∀ r q, ∀ᵐ ω ∂(P r), ‖WithLp.toLp 2 (v r q ω)‖ ^ 2 ≤ C₁)
    (z : ℂ) (hz : 0 < z.im) :
    let _ : ∀ r, Nonempty (Fin (R r) × Fin (D r)) := fun r ↦ ⟨(⟨0, hR_pos r⟩, ⟨0, hD_pos r⟩)⟩
    Tendsto (fun r ↦ ∫ ω,
      ‖resolventTransform
          ((blockAdjacencyMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω)).spectralMeasure
            (isHermitian_blockAdjacencyMatrix _ _) : Measure ℝ) z -
        ∫ ω', resolventTransform
          ((blockAdjacencyMatrix (fun q ↦ ξ r q ω') (fun q ↦ v r q ω')).spectralMeasure
            (isHermitian_blockAdjacencyMatrix _ _) : Measure ℝ) z ∂(P r)‖ ^ 2
        ∂(P r)) atTop (𝓝 0) := by
  let _ : ∀ r, Nonempty (Fin (R r) × Fin (D r)) := fun r ↦ ⟨(⟨0, hR_pos r⟩, ⟨0, hD_pos r⟩)⟩
  have hrew (r : ℕ) :
      (∫ ω, ‖resolventTransform
          ((blockAdjacencyMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω)).spectralMeasure
            (isHermitian_blockAdjacencyMatrix _ _) : Measure ℝ) z -
        ∫ ω', resolventTransform
          ((blockAdjacencyMatrix (fun q ↦ ξ r q ω') (fun q ↦ v r q ω')).spectralMeasure
            (isHermitian_blockAdjacencyMatrix _ _) : Measure ℝ) z ∂(P r)‖ ^ 2 ∂(P r)) =
      ((R r : ℝ) * (D r : ℝ))⁻¹ ^ 2 *
        ∫ ω, ‖((1 : Matrix (Fin (R r) × Fin (D r)) (Fin (R r) × Fin (D r)) ℂ) *
            ((symmetricRankTwoSum (fun a ↦ ξ r a ω) (fun a ↦ blockUnitVec a.1.1 (v r a ω))
              (fun a ↦ blockUnitVec a.1.2 (v r a ω))).map Complex.ofReal - z • 1)⁻¹).trace -
          ∫ ω', ((1 : Matrix (Fin (R r) × Fin (D r)) (Fin (R r) × Fin (D r)) ℂ) *
            ((symmetricRankTwoSum (fun a ↦ ξ r a ω') (fun a ↦ blockUnitVec a.1.1 (v r a ω'))
              (fun a ↦ blockUnitVec a.1.2 (v r a ω'))).map Complex.ofReal - z • 1)⁻¹).trace
            ∂(P r)‖ ^ 2 ∂(P r) := by
    have hpt (ω : Ω r) : resolventTransform
        ((blockAdjacencyMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω)).spectralMeasure
          (isHermitian_blockAdjacencyMatrix _ _) : Measure ℝ) z =
        ((R r : ℂ) * (D r : ℂ))⁻¹ *
          ((1 : Matrix (Fin (R r) × Fin (D r)) (Fin (R r) × Fin (D r)) ℂ) *
            ((symmetricRankTwoSum (fun a ↦ ξ r a ω) (fun a ↦ blockUnitVec a.1.1 (v r a ω))
              (fun a ↦ blockUnitVec a.1.2 (v r a ω))).map Complex.ofReal - z • 1)⁻¹).trace := by
      rw [resolventTransform_spectralMeasure_real (hz := hz.ne'), Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
        blockAdjacencyMatrix_eq_symmetricRankTwoSum, Matrix.one_mul]
    simp_rw [hpt, integral_const_mul, ← mul_sub, norm_mul, norm_inv, norm_mul,
      Complex.norm_natCast, mul_pow, integral_const_mul]
  simp_rw [hrew]
  have hupper (r : ℕ) :
      ((R r : ℝ) * (D r : ℝ))⁻¹ ^ 2 *
        ∫ ω, ‖((1 : Matrix (Fin (R r) × Fin (D r)) (Fin (R r) × Fin (D r)) ℂ) *
            ((symmetricRankTwoSum (fun a ↦ ξ r a ω) (fun a ↦ blockUnitVec a.1.1 (v r a ω))
              (fun a ↦ blockUnitVec a.1.2 (v r a ω))).map Complex.ofReal - z • 1)⁻¹).trace -
          ∫ ω', ((1 : Matrix (Fin (R r) × Fin (D r)) (Fin (R r) × Fin (D r)) ℂ) *
            ((symmetricRankTwoSum (fun a ↦ ξ r a ω') (fun a ↦ blockUnitVec a.1.1 (v r a ω'))
              (fun a ↦ blockUnitVec a.1.2 (v r a ω'))).map Complex.ofReal - z • 1)⁻¹).trace
            ∂(P r)‖ ^ 2 ∂(P r) ≤
      (4 * C₁ ^ 2 / z.im ^ 4) * (((R r : ℝ) * p r / (D r : ℝ)) * (D r : ℝ)⁻¹) := by
    have hm_bu (k : Fin (R r)) : Measurable (fun u : Fin (D r) → ℝ ↦ blockUnitVec k u) :=
      measurable_pi_iff.2 fun q ↦ by
        simp only [blockUnitVec_apply]; exact measurable_const.mul (measurable_pi_apply q.2)
    have hξv' : IndepFun (fun ω q ↦ ξ r q ω)
        (fun ω (a : UpperPair (R r)) ↦ (blockUnitVec a.1.1 (v r a ω),
          blockUnitVec a.1.2 (v r a ω))) (P r) := by
      have h1 : Measurable (fun (f : UpperPair (R r) → Fin (D r) → ℝ) (a : UpperPair (R r)) ↦
          (blockUnitVec a.1.1 (f a), blockUnitVec a.1.2 (f a))) :=
        measurable_pi_iff.2 fun a ↦
          ((hm_bu a.1.1).comp (measurable_pi_apply a)).prodMk
            ((hm_bu a.1.2).comp (measurable_pi_apply a))
      exact (hξv r).comp measurable_id h1
    have hb := integral_norm_trace_symmetricRankTwoSum_sub_mean_sq_le_bdd
      (hiξ r)
      (fun a ↦ ((bernoulli_moments (hξ_meas r a) (hp0 r)
        (hξ_bern r a).1 (hξ_bern r a).2).1).mono_exponent (by norm_num))
      (fun a ↦ (hm_bu a.1.1).comp_aemeasurable (hv_meas r a))
      (fun a ↦ (hm_bu a.1.2).comp_aemeasurable (hv_meas r a))
      ((hiv_ind r).comp (fun a u ↦ (blockUnitVec a.1.1 u, blockUnitVec a.1.2 u))
        fun a ↦ (hm_bu a.1.1).prodMk (hm_bu a.1.2)) hξv' 1 hz.ne' fun a ↦
        (hC₁_bdd r a).mono fun ω hvω ↦ by
          simp only [Function.comp_apply, norm_toLp_blockUnitVec]; exact ⟨hvω, hvω⟩
    have h1_op : ‖(1 : Matrix (Fin (R r) × Fin (D r)) (Fin (R r) × Fin (D r)) ℂ)‖ ≤ 1 :=
      Matrix.l2_opNorm_one_le
    have hsum_xi : ∑ a : UpperPair (R r), ∫ ω, ξ r a ω ^ 2 ∂(P r) ≤ (R r : ℝ) ^ 2 * p r := by
      simp_rw [fun a ↦ (bernoulli_moments (hξ_meas r a) (hp0 r)
          (hξ_bern r a).1 (hξ_bern r a).2).2.2,
        Finset.sum_const, Finset.card_univ, card_upperPair, nsmul_eq_mul]
      have hcard_le : ((R r * (R r - 1) / 2 : ℕ) : ℝ) ≤ (R r : ℝ) ^ 2 := by
        exact_mod_cast ((Nat.div_le_self _ 2).trans
          (Nat.mul_le_mul_left _ (Nat.sub_le _ _))).trans_eq (sq (R r)).symm
      exact mul_le_mul_of_nonneg_right hcard_le (hp0 r)
    have hR_pos' : (0 : ℝ) < R r := Nat.cast_pos.mpr (hR_pos r)
    have hD_pos' : (0 : ℝ) < D r := Nat.cast_pos.mpr (hD_pos r)
    have h1 : 4 * C₁ ^ 2 *
        ‖(1 : Matrix (Fin (R r) × Fin (D r)) (Fin (R r) × Fin (D r)) ℂ)‖ ^ 2 / z.im ^ 4 *
        ∑ a : UpperPair (R r), ∫ ω, ξ r a ω ^ 2 ∂(P r) ≤
        (4 * C₁ ^ 2 / z.im ^ 4) * ((R r : ℝ) ^ 2 * p r) := by
      have hsq1 : ‖(1 : Matrix (Fin (R r) × Fin (D r)) (Fin (R r) × Fin (D r)) ℂ)‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (1 : Matrix (Fin (R r) × Fin (D r)) (Fin (R r) × Fin (D r)) ℂ)]
      have hdiv : 4 * C₁ ^ 2 *
          ‖(1 : Matrix (Fin (R r) × Fin (D r)) (Fin (R r) × Fin (D r)) ℂ)‖ ^ 2 / z.im ^ 4 ≤
          4 * C₁ ^ 2 / z.im ^ 4 :=
        div_le_div_of_nonneg_right (by nlinarith [sq_nonneg C₁]) (by positivity)
      exact mul_le_mul hdiv hsum_xi
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
    calc ((R r : ℝ) * (D r : ℝ))⁻¹ ^ 2 * _
        ≤ ((R r : ℝ) * (D r : ℝ))⁻¹ ^ 2 * ((4 * C₁ ^ 2 / z.im ^ 4) * ((R r : ℝ) ^ 2 * p r)) :=
          mul_le_mul_of_nonneg_left (hb.trans h1) (sq_nonneg _)
      _ = (4 * C₁ ^ 2 / z.im ^ 4) * (p r * (D r : ℝ)⁻¹ ^ 2) := by
          field_simp [hR_pos'.ne', hD_pos'.ne']
      _ ≤ (4 * C₁ ^ 2 / z.im ^ 4) * (((R r : ℝ) * p r / (D r : ℝ)) * (D r : ℝ)⁻¹) := by
          have hR1 : (1 : ℝ) ≤ R r := by exact_mod_cast hR_pos r
          have hp := hp0 r
          have hstep : p r * (D r : ℝ)⁻¹ ^ 2 ≤ ((R r : ℝ) * p r / (D r : ℝ)) * (D r : ℝ)⁻¹ := by
            calc p r * (D r : ℝ)⁻¹ ^ 2 = (1 * p r) * ((D r : ℝ)⁻¹ * (D r : ℝ)⁻¹) := by ring
              _ ≤ ((R r : ℝ) * p r) * ((D r : ℝ)⁻¹ * (D r : ℝ)⁻¹) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR1 hp) (by positivity)
              _ = ((R r : ℝ) * p r / (D r : ℝ)) * (D r : ℝ)⁻¹ := by ring
          exact mul_le_mul_of_nonneg_left hstep (by positivity)
  have hlim_rhs : Tendsto
      (fun r ↦ (4 * C₁ ^ 2 / z.im ^ 4) * (((R r : ℝ) * p r / (D r : ℝ)) * (D r : ℝ)⁻¹))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hc_lim.mul
      ((tendsto_natCast_atTop_atTop.comp hD).inv_tendsto_atTop)).const_mul (4 * C₁ ^ 2 / z.im ^ 4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs (fun r ↦ ?_) hupper
  exact mul_nonneg (sq_nonneg (((R r : ℝ) * (D r : ℝ))⁻¹)) (integral_nonneg fun _ ↦ sq_nonneg _)

private lemma blockTrace_avg_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R D : ℕ} (hR : 1 ≤ R) (hD : 1 ≤ D)
    {ξ : UpperPair R → Ω → ℝ} (hξ_meas : ∀ b, AEMeasurable (ξ b) P)
    {v : UpperPair R → Ω → Fin D → ℝ} (hv_meas : ∀ b, AEMeasurable (v b) P)
    {z : ℂ} (hz : 4 ≤ z.im) :
    let G : Ω → Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ := fun ω ↦
      ((blockAdjacencyMatrix (fun b ↦ ξ b ω) (fun b ↦ v b ω)).map Complex.ofReal - z • 1)⁻¹
    let f : ℂ := ((R : ℂ) * (D : ℂ))⁻¹ * ∫ ω, (G ω).trace ∂P
    let f_blk : Fin R → ℂ := fun q ↦ ∫ ω, (blockCrossCovℂ D q q * G ω).trace ∂P
    (∀ ω, ‖G ω‖ ≤ 1 / 4) ∧ (∀ q, ‖f_blk q‖ ≤ 1 / 4) ∧
      f = (R : ℂ)⁻¹ * ∑ q : Fin R, f_blk q ∧ ‖f‖ ≤ 1 / 4 := by
  intro G f f_blk
  have hz_pos : 0 < z.im := lt_of_lt_of_le (by norm_num) hz
  have hR_pos' : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hG_bdd (ω : Ω) : ‖G ω‖ ≤ 1 / 4 := by
    have hb := (isHermitian_blockAdjacencyMatrix (fun b ↦ ξ b ω)
      (fun b ↦ v b ω)).map_ofReal.l2_opNorm_inv_sub_smul_one_le hz_pos.ne'
    change ‖G ω‖ ≤ |z.im|⁻¹ at hb; rw [abs_of_pos hz_pos] at hb
    exact hb.trans (by rw [inv_le_comm₀ hz_pos (by norm_num)]; linarith)
  have hf_blk_bdd (q : Fin R) : ‖f_blk q‖ ≤ 1 / 4 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi := ((blockTrace_memLp hD q q
      (aemeasurable_inv_blockAdjacency hξ_meas hv_meas z) hG_bdd).integrable one_le_two).norm
    exact (integral_mono_ae hi (integrable_const _) (.of_forall fun ω ↦
      (norm_trace_blockCrossCovℂ_mul_le hD q q (G ω)).trans (hG_bdd ω))).trans_eq (by simp)
  have hf_avg : f = (R : ℂ)⁻¹ * ∑ q : Fin R, f_blk q := by
    have hint (q : Fin R) : Integrable (fun ω ↦ (blockCrossCovℂ D q q * G ω).trace) P :=
      (blockTrace_memLp hD q q
        (aemeasurable_inv_blockAdjacency hξ_meas hv_meas z) hG_bdd).integrable one_le_two
    have hsum : ∑ q : Fin R, f_blk q = ((D : ℕ) : ℂ)⁻¹ * ∫ ω, (G ω).trace ∂P := by
      rw [← integral_finsetSum _ fun q _ ↦ hint q]
      simp_rw [sum_trace_blockCrossCovℂ_self_mul]; rw [integral_const_mul]
    rw [hsum]; dsimp only [f]; ring
  have hf_bdd : ‖f‖ ≤ 1 / 4 := by
    rw [hf_avg, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ q : Fin R, f_blk q‖ ≤ (R : ℝ) * (1 / 4) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q _ ↦ hf_blk_bdd q).trans_eq (by simp))
    exact (mul_le_mul_of_nonneg_left hsum
      (inv_nonneg.mpr hR_pos'.le)).trans_eq (by field_simp [hR_pos'.ne'])
  exact ⟨hG_bdd, hf_blk_bdd, hf_avg, hf_bdd⟩

private lemma blockResolvent_mid1_aux {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {R D : ℕ} (hR : 1 ≤ R) (hD : 1 ≤ D)
    {p c err_pair : ℝ} (hp0 : 0 ≤ p) (hcr_le : (R : ℝ) * p / (D : ℝ) ≤ c + 1)
    (herr_nn : 0 ≤ err_pair) {F : UpperPair R → Bool → ℂ}
    {G : Ω → Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ}
    (hG_meas : AEMeasurable G P) (hG_bdd : ∀ ω, ‖G ω‖ ≤ 1 / 4) (hGT : ∀ ω, (G ω)ᵀ = G ω)
    (q : Fin R) (hpair : ∀ a s, pairLeftBlock a s = q → ‖F a s‖ ≤
      p * (err_pair + 16 * ‖∫ ω, (blockCrossCovℂ D (pairRightBlock a s) q * G ω).trace ∂P‖)) :
    ‖((D : ℕ) : ℂ)⁻¹ * ∑ a : UpperPair R, ∑ s : Bool,
      if pairLeftBlock a s = q then F a s else 0‖ ≤
      (c + 1) * (err_pair + 16 * (Real.sqrt R)⁻¹) := by
  have hR_pos' : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hD_pos' : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  let term : Fin R → ℝ := fun k ↦
    p * (err_pair + 16 * ‖∫ ω, (blockCrossCovℂ D k q * G ω).trace ∂P‖)
  have hsum_le : ‖∑ a : UpperPair R, ∑ s : Bool,
      if pairLeftBlock a s = q then F a s else 0‖ ≤
      p * ((R : ℝ) * err_pair +
        16 * ∑ k : Fin R, ‖∫ ω, (blockCrossCovℂ D k q * G ω).trace ∂P‖) := by
    have h1 : ‖∑ a : UpperPair R, ∑ s : Bool,
        if pairLeftBlock a s = q then F a s else 0‖ ≤
        ∑ a : UpperPair R, ∑ s : Bool,
          if pairLeftBlock a s = q then term (pairRightBlock a s) else 0 :=
      (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun a _ ↦
        (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun s _ ↦ by
          split_ifs with hs <;> [exact hpair a s hs; simp]))
    have h2 : (∑ a : UpperPair R, ∑ s : Bool,
        if pairLeftBlock a s = q then term (pairRightBlock a s) else 0) =
        ∑ k : Fin R, if k ≠ q then term k else 0 := by
      apply Complex.ofReal_injective; push_cast
      simp only [apply_ite Complex.ofReal, Complex.ofReal_zero]
      exact sum_pairLeftBlock_eq q (fun k ↦ ((term k : ℝ) : ℂ))
    have h3 : (∑ k : Fin R, if k ≠ q then term k else 0) ≤ ∑ k : Fin R, term k :=
      Finset.sum_le_sum fun k _ ↦ by split_ifs <;> [exact le_rfl; (dsimp only [term]; positivity)]
    have h4 : (∑ k : Fin R, term k) = p * ((R : ℝ) * err_pair +
        16 * ∑ k : Fin R, ‖∫ ω, (blockCrossCovℂ D k q * G ω).trace ∂P‖) := by
      dsimp only [term]
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
    exact h1.trans (h2.le.trans (h3.trans_eq h4))
  have hsqR : Real.sqrt R * (Real.sqrt R)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hR_pos').ne'
  have hR_sqrt_inv : (R : ℝ) * (Real.sqrt R)⁻¹ = Real.sqrt R := by
    calc (R : ℝ) * (Real.sqrt R)⁻¹ = (Real.sqrt R * Real.sqrt R) * (Real.sqrt R)⁻¹ := by
          rw [Real.mul_self_sqrt hR_pos'.le]
      _ = Real.sqrt R := by rw [mul_assoc, hsqR, mul_one]
  have hcs : ∑ k : Fin R, ‖∫ ω, (blockCrossCovℂ D k q * G ω).trace ∂P‖ ≤ Real.sqrt R := by
    have hint_k (k : Fin R) : Integrable (fun ω ↦ ‖(blockCrossCovℂ D k q * G ω).trace‖) P :=
      ((blockTrace_memLp hD k q hG_meas hG_bdd).integrable one_le_two).norm
    refine (Finset.sum_le_sum fun k _ ↦ norm_integral_le_integral_norm _).trans ?_
    rw [← integral_finsetSum _ fun k _ ↦ hint_k k]
    refine (integral_mono_ae (integrable_finsetSum _ fun k _ ↦ hint_k k)
      (integrable_const (Real.sqrt R)) (.of_forall fun ω ↦ ?_)).trans_eq (by simp)
    have hb := (inv_card_sum_norm_trace_blockCrossCovℂ_mul_le hR hD q (hGT ω)).trans
      (mul_le_mul_of_nonneg_left ((hG_bdd ω).trans (by norm_num : (1 / 4 : ℝ) ≤ 1)) (by positivity))
    calc ∑ k : Fin R, ‖(blockCrossCovℂ D k q * G ω).trace‖
        = (R : ℝ) * ((R : ℝ)⁻¹ * ∑ k : Fin R, ‖(blockCrossCovℂ D k q * G ω).trace‖) := by
          field_simp [hR_pos'.ne']
      _ ≤ (R : ℝ) * ((Real.sqrt R)⁻¹ * 1) := mul_le_mul_of_nonneg_left hb hR_pos'.le
      _ = Real.sqrt R := by rw [mul_one]; exact hR_sqrt_inv
  have herr2 : 0 ≤ err_pair + 16 * (Real.sqrt R)⁻¹ := by positivity
  refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hD_pos'.le)).trans ?_
  calc (D : ℝ)⁻¹ * (p * ((R : ℝ) * err_pair +
        16 * ∑ k : Fin R, ‖∫ ω, (blockCrossCovℂ D k q * G ω).trace ∂P‖))
      ≤ (D : ℝ)⁻¹ * (p * ((R : ℝ) * err_pair + 16 * Real.sqrt R)) := by gcongr
    _ = ((R : ℝ) * p / (D : ℝ)) * (err_pair + 16 * (Real.sqrt R)⁻¹) := by
        rw [div_eq_mul_inv]; linear_combination ((D : ℝ)⁻¹ * p * 16) * hR_sqrt_inv.symm
    _ ≤ (c + 1) * (err_pair + 16 * (Real.sqrt R)⁻¹) := mul_le_mul_of_nonneg_right hcr_le herr2

private lemma blockResolvent_mid2_aux {R : ℕ} (hR : 1 ≤ R) {c : ℝ}
    {c_r f : ℂ} {f_blk : Fin R → ℂ} (hcr : ‖c_r‖ ≤ c + 1)
    (hf_blk : ∀ k, ‖f_blk k‖ ≤ 1 / 4) (hf : ‖f‖ ≤ 1 / 4) (q : Fin R) :
    ‖c_r * ((R : ℂ)⁻¹ * ∑ a : UpperPair R, ∑ s : Bool,
        if pairLeftBlock a s = q then
          1 - (1 - f_blk (pairLeftBlock a s) * f_blk (pairRightBlock a s))⁻¹
        else 0) -
      c_r * ((R : ℂ)⁻¹ * ∑ a : UpperPair R, ∑ s : Bool,
        if pairLeftBlock a s = q then 1 - (1 - f_blk q * f)⁻¹ else 0)‖ ≤
      (c + 1) * (⨆ k : Fin R, ‖f - f_blk k‖) := by
  have hR_pos' : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  let Δ : ℝ := ⨆ k : Fin R, ‖f - f_blk k‖
  have hΔ_nn : 0 ≤ Δ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hΔ_ge (k : Fin R) : ‖f - f_blk k‖ ≤ Δ :=
    le_ciSup (Finite.bddAbove_range fun i : Fin R ↦ ‖f - f_blk i‖) k
  rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  have hdiff_s : (∑ a : UpperPair R, ((∑ s : Bool,
      if pairLeftBlock a s = q then
        1 - (1 - f_blk (pairLeftBlock a s) * f_blk (pairRightBlock a s))⁻¹ else 0) -
      ∑ s : Bool, if pairLeftBlock a s = q then 1 - (1 - f_blk q * f)⁻¹ else 0)) =
      ∑ a : UpperPair R, ∑ s : Bool, if pairLeftBlock a s = q then
        (1 - (1 - f_blk (pairLeftBlock a s) * f_blk (pairRightBlock a s))⁻¹) -
          (1 - (1 - f_blk q * f)⁻¹) else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
  rw [hdiff_s, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
  have h1 : ‖∑ a : UpperPair R, ∑ s : Bool, if pairLeftBlock a s = q then
      (1 - (1 - f_blk (pairLeftBlock a s) * f_blk (pairRightBlock a s))⁻¹) -
        (1 - (1 - f_blk q * f)⁻¹) else 0‖ ≤
      ∑ a : UpperPair R, ∑ s : Bool, if pairLeftBlock a s = q then Δ else 0 :=
    (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun a _ ↦
      (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun s _ ↦ by
        split_ifs with hs
        · rw [hs, show (1 - (1 - f_blk q * f_blk (pairRightBlock a s))⁻¹) -
              (1 - (1 - f_blk q * f)⁻¹) =
              (1 - f_blk q * f)⁻¹ - (1 - f_blk q * f_blk (pairRightBlock a s))⁻¹ by ring]
          exact (norm_inv_one_sub_mul_sub_le (hf_blk q) hf (hf_blk q) (hf_blk _)).trans
            (by simpa using hΔ_ge (pairRightBlock a s))
        · simp))
  have h2 : (∑ a : UpperPair R, ∑ s : Bool, if pairLeftBlock a s = q then Δ else 0) ≤
      (R : ℝ) * Δ := by
    have hR : (∑ a : UpperPair R, ∑ s : Bool, if pairLeftBlock a s = q then Δ else 0) =
        ∑ k : Fin R, if k ≠ q then Δ else 0 := by
      apply Complex.ofReal_injective; push_cast
      simp only [apply_ite Complex.ofReal, Complex.ofReal_zero]
      exact sum_pairLeftBlock_eq q (fun _ ↦ ((Δ : ℝ) : ℂ))
    rw [hR]; refine (Finset.sum_le_sum (g := fun _ ↦ Δ) fun _ _ ↦ ?_).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])
    split_ifs <;> [exact le_rfl; exact hΔ_nn]
  have hprod : ‖c_r‖ * ((R : ℝ)⁻¹ * ((R : ℝ) * Δ)) ≤ (c + 1) * Δ := by
    rw [show (R : ℝ)⁻¹ * ((R : ℝ) * Δ) = Δ by field_simp [hR_pos'.ne']]
    exact mul_le_mul_of_nonneg_right hcr hΔ_nn
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1.trans h2)
    (inv_nonneg.mpr hR_pos'.le)) (norm_nonneg c_r)).trans hprod

private lemma blockResolvent_avg_aux {R : ℕ} (hR : 1 ≤ R) {c : ℝ} (hc : 0 ≤ c)
    {z α f : ℂ} {f_blk : Fin R → ℂ} {err_blk : ℝ} (hz_c : 4 * (c + 1) + 4 ≤ z.im)
    (hα : ‖α‖ ≤ c + 1) (hf_blk : ∀ k, ‖f_blk k‖ ≤ 1 / 4) (hf : ‖f‖ ≤ 1 / 4)
    (hf_avg : f = (R : ℂ)⁻¹ * ∑ q : Fin R, f_blk q) (hblk : ∀ q : Fin R,
      ‖(z * f_blk q + 1) - (α - α * (1 - f * f_blk q)⁻¹)‖ ≤
        err_blk + (c + 1) * (⨆ k : Fin R, ‖f - f_blk k‖)) :
    let Δ : ℝ := ⨆ q : Fin R, ‖f - f_blk q‖
    Δ ≤ (1 / 2) * err_blk ∧
      ‖(z * f + 1) - (α - α * (1 - f * f)⁻¹)‖ ≤ err_blk + 2 * (c + 1) * Δ := by
  intro Δ; have hR_pos' : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hΔ_ge (k : Fin R) : ‖f - f_blk k‖ ≤ Δ :=
    le_ciSup (Finite.bddAbove_range fun i : Fin R ↦ ‖f - f_blk i‖) k
  have hfavg_eq : ‖(z * f + 1) - (α - α * (1 - f * f)⁻¹)‖ ≤ err_blk + 2 * (c + 1) * Δ := by
    have hR1 : (R : ℂ)⁻¹ * (R : ℂ) = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
    have hf_avg' : z * f + 1 = (R : ℂ)⁻¹ * ∑ q : Fin R, (z * f_blk q + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum, mul_add, hR1, hf_avg]; ring
    have h1 : ‖(z * f + 1) - (R : ℂ)⁻¹ * ∑ q : Fin R, (α - α * (1 - f * f_blk q)⁻¹)‖ ≤
        err_blk + (c + 1) * Δ := by
      rw [hf_avg', ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
      have hs : ‖∑ q : Fin R, ((z * f_blk q + 1) - (α - α * (1 - f * f_blk q)⁻¹))‖ ≤
          (R : ℝ) * (err_blk + (c + 1) * Δ) :=
        (norm_sum_le Finset.univ _).trans ((Finset.sum_le_sum fun q _ ↦ hblk q).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      exact (mul_le_mul_of_nonneg_left hs
        (inv_nonneg.mpr hR_pos'.le)).trans_eq (by field_simp [hR_pos'.ne'])
    have h2 : ‖(R : ℂ)⁻¹ * ∑ q : Fin R, (α - α * (1 - f * f_blk q)⁻¹) -
        (α - α * (1 - f * f)⁻¹)‖ ≤ (c + 1) * Δ := by
      have heq : (R : ℂ)⁻¹ * ∑ q : Fin R, (α - α * (1 - f * f_blk q)⁻¹) - (α - α * (1 - f * f)⁻¹) =
          (R : ℂ)⁻¹ * ∑ q : Fin R, α * ((1 - f * f)⁻¹ - (1 - f * f_blk q)⁻¹) := by
        have hconst : ∑ _ : Fin R, (α - α * (1 - f * f)⁻¹) = (R : ℂ) * (α - α * (1 - f * f)⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hsub : ∑ q : Fin R, (α - α * (1 - f * f_blk q)⁻¹) -
            ∑ _ : Fin R, (α - α * (1 - f * f)⁻¹) =
            ∑ q : Fin R, α * ((1 - f * f)⁻¹ - (1 - f * f_blk q)⁻¹) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [← hsub, mul_sub, hconst, ← mul_assoc, hR1, one_mul]
      rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
      have hterm (q : Fin R) : ‖α * ((1 - f * f)⁻¹ - (1 - f * f_blk q)⁻¹)‖ ≤ (c + 1) * Δ := by
        rw [norm_mul]; exact mul_le_mul hα ((norm_inv_one_sub_mul_sub_le hf hf hf (hf_blk q)).trans
          (by simpa using hΔ_ge q)) (norm_nonneg _) (by positivity)
      have hs : ‖∑ q : Fin R, α * ((1 - f * f)⁻¹ - (1 - f * f_blk q)⁻¹)‖ ≤
          (R : ℝ) * ((c + 1) * Δ) :=
        (norm_sum_le Finset.univ _).trans ((Finset.sum_le_sum fun q _ ↦ hterm q).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul]))
      exact (mul_le_mul_of_nonneg_left hs
        (inv_nonneg.mpr hR_pos'.le)).trans_eq (by field_simp [hR_pos'.ne'])
    have htri := norm_add_le
      ((z * f + 1) - (R : ℂ)⁻¹ * ∑ q : Fin R, (α - α * (1 - f * f_blk q)⁻¹))
      ((R : ℂ)⁻¹ * ∑ q : Fin R, (α - α * (1 - f * f_blk q)⁻¹) - (α - α * (1 - f * f)⁻¹))
    rw [sub_add_sub_cancel] at htri; linarith
  have hΔ_le : Δ ≤ (1 / 2) * err_blk := by
    have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
    have hq_le (q : Fin R) :
        ‖f - f_blk q‖ ≤ (2 * err_blk + 4 * (c + 1) * Δ) / (4 * (c + 1) + 4) := by
      have hsplit : z * (f - f_blk q) = ((z * f + 1) - (α - α * (1 - f * f)⁻¹)) -
          ((z * f_blk q + 1) - (α - α * (1 - f * f_blk q)⁻¹)) -
          α * ((1 - f * f)⁻¹ - (1 - f * f_blk q)⁻¹) := by ring
      have hnorm : z.im * ‖f - f_blk q‖ ≤ 2 * err_blk + 4 * (c + 1) * Δ := by
        have h1 : z.im * ‖f - f_blk q‖ ≤ ‖z * (f - f_blk q)‖ := by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right
            ((le_abs_self _).trans (Complex.abs_im_le_norm z)) (norm_nonneg _)
        rw [hsplit] at h1
        have h2 := (norm_sub_le (((z * f + 1) - (α - α * (1 - f * f)⁻¹)) -
            ((z * f_blk q + 1) - (α - α * (1 - f * f_blk q)⁻¹)))
          (α * ((1 - f * f)⁻¹ - (1 - f * f_blk q)⁻¹))).trans (add_le_add (norm_sub_le _ _) le_rfl)
        rw [norm_mul] at h2
        have h3 := mul_le_mul hα ((norm_inv_one_sub_mul_sub_le hf hf hf (hf_blk q)).trans
          (by simpa using hΔ_ge q)) (norm_nonneg _) (by positivity)
        have hbq : ‖(z * f_blk q + 1) - (α - α * (1 - f * f_blk q)⁻¹)‖ ≤ err_blk + (c + 1) * Δ :=
          hblk q
        linarith
      rw [le_div_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_right hz_c (norm_nonneg (f - f_blk q))]
    have hsup := ciSup_le hq_le; rw [le_div_iff₀ (by linarith)] at hsup; linarith
  exact ⟨hΔ_le, hfavg_eq⟩

private lemma blockResolvent_lhs_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {R D : ℕ} (hD : 1 ≤ D)
    {ξ : UpperPair R → Ω → ℝ} (hξ_meas : ∀ b, AEMeasurable (ξ b) P)
    {v : UpperPair R → Ω → Fin D → ℝ} (hv_meas : ∀ b, AEMeasurable (v b) P)
    (hξ_01 : ∀ b, ∀ᵐ ω ∂P, ξ b ω ∈ ({0, 1} : Set ℝ))
    {C₁ : ℝ} (hv_bdd1 : ∀ b, ∀ᵐ ω ∂P, ‖WithLp.toLp 2 (v b ω)‖ ^ 2 ≤ C₁)
    {z : ℂ} (hz_4 : 4 ≤ z.im) (q : Fin R) :
    let G : Ω → Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ := fun ω ↦
      ((blockAdjacencyMatrix (fun b ↦ ξ b ω) (fun b ↦ v b ω)).map Complex.ofReal - z • 1)⁻¹
    z * (∫ ω, (blockCrossCovℂ D q q * G ω).trace ∂P) + 1 =
      ((D : ℕ) : ℂ)⁻¹ * ∑ a : UpperPair R, ∑ s : Bool,
        if pairLeftBlock a s = q then
          ∫ ω, (ξ a ω : ℂ) * (vecOfReal (blockUnitVec (pairLeftBlock a s) (v a ω)) ⬝ᵥ
            (G ω *ᵥ vecOfReal (blockUnitVec (pairRightBlock a s) (v a ω)))) ∂P else 0 := by
  intro G
  have hz_pos : 0 < z.im := lt_of_lt_of_le (by norm_num) hz_4
  have hG_bdd (ω : Ω) : ‖G ω‖ ≤ 1 / 4 := by
    have hb := (isHermitian_blockAdjacencyMatrix (fun b ↦ ξ b ω)
      (fun b ↦ v b ω)).map_ofReal.l2_opNorm_inv_sub_smul_one_le hz_pos.ne'
    change ‖G ω‖ ≤ |z.im|⁻¹ at hb; rw [abs_of_pos hz_pos] at hb
    exact hb.trans (by rw [inv_le_comm₀ hz_pos (by norm_num)]; linarith)
  have hG_meas : AEMeasurable G P := aemeasurable_inv_blockAdjacency hξ_meas hv_meas z
  have hGT (ω : Ω) : (G ω)ᵀ = G ω := IsHermitian.transpose_inv_map_ofReal_sub_smul_one
    (isHermitian_blockAdjacencyMatrix (fun b ↦ ξ b ω) (fun b ↦ v b ω)) z
  have hres (ω : Ω) : z * (blockCrossCovℂ D q q * G ω).trace + 1 =
      ((D : ℕ) : ℂ)⁻¹ * ∑ a : UpperPair R, ∑ s : Bool,
        if pairLeftBlock a s = q then
          (ξ a ω : ℂ) * (vecOfReal (blockUnitVec (pairLeftBlock a s) (v a ω)) ⬝ᵥ
            (G ω *ᵥ vecOfReal (blockUnitVec (pairRightBlock a s) (v a ω)))) else 0 := by
    have hinv : ((blockAdjacencyMatrix (fun b ↦ ξ b ω) (fun b ↦ v b ω)).map Complex.ofReal -
        z • 1) * G ω = 1 :=
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp
        ((isHermitian_blockAdjacencyMatrix (fun b ↦ ξ b ω)
          (fun b ↦ v b ω)).map_ofReal.isUnit_sub_smul_one_of_im_ne_zero hz_pos.ne'))
    have h2 : (blockAdjacencyMatrix (fun b ↦ ξ b ω) (fun b ↦ v b ω)).map Complex.ofReal *
        G ω = z • G ω + 1 := by
      have hsub : (blockAdjacencyMatrix (fun b ↦ ξ b ω)
          (fun b ↦ v b ω)).map Complex.ofReal * G ω - z • G ω = 1 := by
        simpa [Matrix.sub_mul, Matrix.smul_mul] using hinv
      rw [← hsub]; simp
    have htr := congrArg (fun M ↦ (blockCrossCovℂ D q q * M).trace) h2
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, trace_blockCrossCovℂ_self hD q] at htr
    rw [← htr, trace_blockCrossCovℂ_mul_blockAdjacency_mul q q _ _ (hGT ω)]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Fintype.sum_bool]
    simp only [pairLeftBlock_def, pairRightBlock_def, ↓reduceIte, Bool.false_eq_true, eq_comm]
    by_cases hq1 : q = a.1.1 <;> by_cases hq2 : q = a.1.2 <;>
      simp only [hq1, hq2, ↓reduceIte, ne_of_lt a.2, (ne_of_lt a.2).symm, mul_add, add_zero,
        mul_zero]
  have hint_z : Integrable (fun ω ↦ (blockCrossCovℂ D q q * G ω).trace) P :=
    (blockTrace_memLp hD q q hG_meas hG_bdd).integrable one_le_two
  have hint_term (k₁ k₂ : Fin R) (a : UpperPair R) :
      Integrable (fun ω ↦ (ξ a ω : ℂ) * (vecOfReal (blockUnitVec k₁ (v a ω)) ⬝ᵥ
        (G ω *ᵥ vecOfReal (blockUnitVec k₂ (v a ω))))) P := by
    refine (integrable_const C₁).mono'
      ((Complex.continuous_ofReal.measurable.comp_aemeasurable (hξ_meas a)).mul
        (aemeasurable_dotProduct_mulVec_blockUnitVec k₁ k₂ (hv_meas a)
          hG_meas)).aestronglyMeasurable ?_
    filter_upwards [hξ_01 a, hv_bdd1 a] with ω h01 hvω
    have hξle : |ξ a ω| ≤ 1 := by
      rcases mem_insert_iff.mp h01 with h0 | h1
      · simp [h0]
      · have h1' : ξ a ω = 1 := mem_singleton_iff.mp h1; simp [h1']
    have hb := norm_dotProduct_mulVec_vecOfReal_le (G ω)
      (blockUnitVec k₁ (v a ω)) (blockUnitVec k₂ (v a ω))
    rw [norm_toLp_blockUnitVec, norm_toLp_blockUnitVec, mul_assoc, ← sq] at hb
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hG1 : ‖G ω‖ ≤ 1 := (hG_bdd ω).trans (by norm_num)
    have h2 : ‖vecOfReal (blockUnitVec k₁ (v a ω)) ⬝ᵥ
        (G ω *ᵥ vecOfReal (blockUnitVec k₂ (v a ω)))‖ ≤ C₁ := by
      nlinarith [norm_nonneg (G ω), sq_nonneg ‖WithLp.toLp 2 (v a ω)‖]
    exact (mul_le_mul hξle h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h1 := congrArg (fun fn : Ω → ℂ ↦ ∫ ω, fn ω ∂P) (funext hres)
  rw [integral_add (hint_z.const_mul z) (integrable_const 1), integral_const_mul,
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun s _ ↦ by
      split_ifs <;> [exact hint_term _ _ a; exact integrable_const 0]] at h1
  refine h1.trans ?_; congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun s _ ↦ by
    split_ifs <;> [exact hint_term _ _ a; exact integrable_const 0]]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; split_ifs <;> [rfl; simp]

private lemma blockResolvent_selfConsistent_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {R D : ℕ} (hR2 : 2 ≤ R) (hD : 1 ≤ D)
    {p c C₀ C₁ ε V : ℝ} (hp0 : 0 ≤ p) (hc : 0 ≤ c) (hC₀ : 0 ≤ C₀) (hC₀_le : C₀ ≤ C₁)
    (hε : 0 ≤ ε) (hV : 0 ≤ V) (hcr_le : (R : ℝ) * p / (D : ℝ) ≤ c + 1)
    {ξ : UpperPair R → Ω → ℝ} (hξ_meas : ∀ b, AEMeasurable (ξ b) P) (hiξ : iIndepFun ξ P)
    (hξ_bern : ∀ b : UpperPair R,
      P (ξ b ⁻¹' {1}) = ENNReal.ofReal p ∧ ∀ᵐ ω ∂P, ξ b ω ∈ ({0, 1} : Set ℝ))
    {v : UpperPair R → Ω → Fin D → ℝ} (hv4 : ∀ b, MemLp (fun ω ↦ WithLp.toLp 2 (v b ω)) 4 P)
    (hv_meas : ∀ b, AEMeasurable (v b) P) (hiv : iIndepFun v P)
    (hξv : IndepFun (fun ω b ↦ ξ b ω) (fun ω b ↦ v b ω) P)
    (hv_iso : ∀ b, secondMomentMatrix P (v b) = (D : ℝ)⁻¹ • 1)
    (hv_bdd : ∀ b, ∀ᵐ ω ∂P, ‖WithLp.toLp 2 (v b ω)‖ ^ 2 ≤ C₀)
    (hvar_q : ∀ (b : UpperPair R) (M : Matrix (Fin D) (Fin D) ℝ), ‖M‖ = 1 →
      variance (fun ω ↦ v b ω ⬝ᵥ (M *ᵥ v b ω)) P ≤ ε)
    {z : ℂ} (hz_4 : 4 ≤ z.im) (hz_C₁ : 24 * C₁ ≤ z.im) (hz_c : 4 * (c + 1) + 4 ≤ z.im)
    (hV_tr : ∀ p' q' : Fin R,
      ∫ ω, ‖(blockCrossCovℂ D p' q' * ((blockAdjacencyMatrix (fun b ↦ ξ b ω)
        (fun b ↦ v b ω)).map Complex.ofReal - z • 1)⁻¹).trace -
        ∫ ω', (blockCrossCovℂ D p' q' * ((blockAdjacencyMatrix (fun b ↦ ξ b ω')
          (fun b ↦ v b ω')).map Complex.ofReal - z • 1)⁻¹).trace ∂P‖ ^ 2 ∂P ≤ V)
    (hU_small : 2 * (2 * ε + 2 * V + 2 * (C₁ / (D : ℝ)) ^ 2) ≤ 1 / 8) :
    let G : Ω → Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ := fun ω ↦
      ((blockAdjacencyMatrix (fun b ↦ ξ b ω) (fun b ↦ v b ω)).map Complex.ofReal - z • 1)⁻¹
    let f : ℂ := ((R : ℂ) * (D : ℂ))⁻¹ * ∫ ω, (G ω).trace ∂P
    let f_blk : Fin R → ℂ := fun q ↦ ∫ ω, (blockCrossCovℂ D q q * G ω).trace ∂P
    let Δ : ℝ := ⨆ q : Fin R, ‖f - f_blk q‖
    let U : ℝ := 2 * ε + 2 * V + 2 * (C₁ / (D : ℝ)) ^ 2
    let err_pair : ℝ := 4 * Real.sqrt U + 64 * Real.sqrt (40 * U) + 128 * U + 18 * (C₁ / (D : ℝ))
    let err_blk : ℝ := (c + 1) * (err_pair + 16 * (Real.sqrt R)⁻¹)
    let α : ℂ := ((R : ℂ) * (p : ℂ) / (D : ℂ)) * (1 - (R : ℂ)⁻¹)
    Δ ≤ (1 / 2) * err_blk ∧
      ‖(z * f + 1) - (α - α * (1 - f * f)⁻¹)‖ ≤ err_blk + 2 * (c + 1) * Δ := by
  intro G f f_blk Δ U err_pair err_blk α
  have hR_pos' : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
  have herr_pair_nn : 0 ≤ err_pair := by
    have : 0 ≤ C₁ := hC₀.trans hC₀_le; dsimp only [err_pair, U]; positivity
  have havg := blockTrace_avg_bounds (by omega) hD hξ_meas hv_meas hz_4
  have hG_bdd : ∀ ω, ‖G ω‖ ≤ 1 / 4 := havg.1
  have hf_blk_bdd : ∀ q, ‖f_blk q‖ ≤ 1 / 4 := havg.2.1
  have hf_avg : f = (R : ℂ)⁻¹ * ∑ q : Fin R, f_blk q := havg.2.2.1
  have hf_bdd : ‖f‖ ≤ 1 / 4 := havg.2.2.2; clear havg
  have hG_meas : AEMeasurable G P := aemeasurable_inv_blockAdjacency hξ_meas hv_meas z
  let c_r : ℂ := (R : ℂ) * (p : ℂ) / (D : ℂ)
  have hcr_norm : ‖c_r‖ ≤ c + 1 := by
    dsimp only [c_r]; rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp0]; exact hcr_le
  have hα_bdd : ‖α‖ ≤ c + 1 := by
    have h1 : ‖(1 : ℂ) - (R : ℂ)⁻¹‖ ≤ 1 := by
      have heq : (1 : ℂ) - (R : ℂ)⁻¹ = ((1 - (R : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ R))))]
      linarith [inv_nonneg.mpr hR_pos'.le]
    change ‖c_r * (1 - (R : ℂ)⁻¹)‖ ≤ c + 1; rw [norm_mul]
    exact (mul_le_mul hcr_norm h1 (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hGT (ω : Ω) : (G ω)ᵀ = G ω := IsHermitian.transpose_inv_map_ofReal_sub_smul_one
    (isHermitian_blockAdjacencyMatrix (fun b ↦ ξ b ω) (fun b ↦ v b ω)) z
  have hlhs_all (q : Fin R) : z * f_blk q + 1 =
      ((D : ℕ) : ℂ)⁻¹ * ∑ a : UpperPair R, ∑ s : Bool,
        if pairLeftBlock a s = q then
          ∫ ω, (ξ a ω : ℂ) * (vecOfReal (blockUnitVec (pairLeftBlock a s) (v a ω)) ⬝ᵥ
            (G ω *ᵥ vecOfReal (blockUnitVec (pairRightBlock a s) (v a ω)))) ∂P else 0 :=
    blockResolvent_lhs_eq hD hξ_meas hv_meas (fun b ↦ (hξ_bern b).2)
      (fun b ↦ (hv_bdd b).mono fun _ h ↦ h.trans hC₀_le) hz_4 q
  have hpair_all (q : Fin R) (a : UpperPair R) (s : Bool) (hs : pairLeftBlock a s = q) :
      ‖∫ ω, (ξ a ω : ℂ) * (vecOfReal (blockUnitVec (pairLeftBlock a s) (v a ω)) ⬝ᵥ
          (G ω *ᵥ vecOfReal (blockUnitVec (pairRightBlock a s) (v a ω)))) ∂P -
        (p : ℂ) * (1 - (1 - f_blk (pairLeftBlock a s) * f_blk (pairRightBlock a s))⁻¹)‖ ≤
      p * (err_pair + 16 * ‖∫ ω, (blockCrossCovℂ D (pairRightBlock a s) q * G ω).trace ∂P‖) :=
    norm_integral_woodbury_pair_sub_inv_le hD hξ_meas hiξ hv_meas hiv hξv a s q hs hp0 hC₀
      hC₀_le hz_4 hz_C₁ hε hV (hξ_bern a) (hv4 a) (hv_iso a) (hv_bdd a) (hvar_q a) le_rfl
      hV_tr hU_small
  have hR1 : (R : ℂ) * (R : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  have hα_def : α = c_r * (1 - (R : ℂ)⁻¹) := rfl
  have hcr_fac : c_r * (R : ℂ)⁻¹ = ((D : ℕ) : ℂ)⁻¹ * (p : ℂ) := by
    dsimp only [c_r]; rw [div_eq_mul_inv]
    linear_combination ((p : ℂ) * (D : ℂ)⁻¹) * hR1
  have herr_blk_def : err_blk = (c + 1) * (err_pair + 16 * (Real.sqrt R)⁻¹) := rfl
  have hΔ_def : Δ = ⨆ q : Fin R, ‖f - f_blk q‖ := rfl
  clear_value G f f_blk Δ U err_pair err_blk α c_r
  have hblk_eq (q : Fin R) :
      ‖(z * f_blk q + 1) - (α - α * (1 - f * f_blk q)⁻¹)‖ ≤
        err_blk + (c + 1) * (⨆ k : Fin R, ‖f - f_blk k‖) := by
    rw [← hΔ_def]
    have hrhs_rep : α - α * (1 - f * f_blk q)⁻¹ =
        c_r * ((R : ℂ)⁻¹ * ∑ a : UpperPair R, ∑ s : Bool,
          if pairLeftBlock a s = q then (1 - (1 - f_blk q * f)⁻¹) else 0) := by
      have hsum1 : (∑ a : UpperPair R, ∑ s : Bool,
          if pairLeftBlock a s = q then (1 - (1 - f_blk q * f)⁻¹) else 0) =
          ((R : ℂ) - 1) * (1 - (1 - f_blk q * f)⁻¹) := by
        have h1 := sum_pairLeftBlock_one (by omega : 1 ≤ R) q
        have h2 : (∑ a : UpperPair R, ∑ s : Bool,
            if pairLeftBlock a s = q then (1 - (1 - f_blk q * f)⁻¹) else 0) =
            (∑ a : UpperPair R, ∑ s : Bool, if pairLeftBlock a s = q then (1 : ℂ) else 0) *
              (1 - (1 - f_blk q * f)⁻¹) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
        rw [h2, h1]
      rw [hsum1, hα_def]
      linear_combination -(c_r * (1 - (1 - f_blk q * f)⁻¹)) * hR1
    let S_mid : ℂ := c_r * ((R : ℂ)⁻¹ * ∑ a : UpperPair R, ∑ s : Bool,
      if pairLeftBlock a s = q then
        (1 - (1 - f_blk (pairLeftBlock a s) * f_blk (pairRightBlock a s))⁻¹) else 0)
    have hmid1 : ‖(z * f_blk q + 1) - S_mid‖ ≤ err_blk := by
      have hdiff : (z * f_blk q + 1) - S_mid =
          ((D : ℕ) : ℂ)⁻¹ * ∑ a : UpperPair R, ∑ s : Bool,
            if pairLeftBlock a s = q then
              (∫ ω, (ξ a ω : ℂ) * (vecOfReal (blockUnitVec (pairLeftBlock a s) (v a ω)) ⬝ᵥ
                (G ω *ᵥ vecOfReal (blockUnitVec (pairRightBlock a s) (v a ω)))) ∂P -
                (p : ℂ) * (1 - (1 - f_blk (pairLeftBlock a s) * f_blk (pairRightBlock a s))⁻¹))
            else 0 := by
        rw [hlhs_all q]; dsimp only [S_mid]
        rw [← mul_assoc, hcr_fac, mul_assoc, ← mul_sub]
        congr 1; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        split_ifs <;> [rfl; simp only [mul_zero, sub_self]]
      rw [hdiff, herr_blk_def]
      exact blockResolvent_mid1_aux (err_pair := err_pair) (by omega) hD hp0 hcr_le
        herr_pair_nn (G := G) hG_meas hG_bdd hGT q (hpair_all q)
    have hmid2 : ‖S_mid - (α - α * (1 - f * f_blk q)⁻¹)‖ ≤ (c + 1) * Δ := by
      rw [hrhs_rep, hΔ_def]
      exact blockResolvent_mid2_aux (f_blk := f_blk) (f := f) (by omega) hcr_norm
        hf_blk_bdd hf_bdd q
    clear_value S_mid
    have htri := norm_add_le ((z * f_blk q + 1) - S_mid) (S_mid - (α - α * (1 - f * f_blk q)⁻¹))
    rw [sub_add_sub_cancel] at htri; linarith
  rw [hΔ_def]
  exact blockResolvent_avg_aux (f_blk := f_blk) (f := f) (by omega) hc hz_c hα_bdd
    hf_blk_bdd hf_bdd hf_avg hblk_eq

private lemma tendsto_integral_resolventTransform_blockAdjacencyMatrix {Ω : ℕ → Type*}
    [∀ r, MeasurableSpace (Ω r)] {P : ∀ r, Measure (Ω r)} [∀ r, IsProbabilityMeasure (P r)]
    {R D : ℕ → ℕ} (hR : Tendsto R atTop atTop) (hD : Tendsto D atTop atTop)
    (hR_pos : ∀ r, 1 ≤ R r) (hD_pos : ∀ r, 1 ≤ D r) {p : ℕ → ℝ} (hp0 : ∀ r, 0 ≤ p r)
    {c : ℝ} (hc : 0 ≤ c) (hc_lim : Tendsto (fun r ↦ (R r : ℝ) * p r / (D r : ℝ)) atTop (𝓝 c))
    {ξ : ∀ r, UpperPair (R r) → Ω r → ℝ} (hξ_meas : ∀ r q, AEMeasurable (ξ r q) (P r))
    (hiξ : ∀ r, iIndepFun (ξ r) (P r)) (hξ_bern : ∀ r (q : UpperPair (R r)),
      P r (ξ r q ⁻¹' {1}) = ENNReal.ofReal (p r) ∧ ∀ᵐ ω ∂(P r), ξ r q ω ∈ ({0, 1} : Set ℝ))
    {v : ∀ r, UpperPair (R r) → Ω r → Fin (D r) → ℝ} (hv_conc : HasQuadraticFormConcentration P D
      (fun r ↦ Fintype.card (UpperPair (R r)))
      (fun r i ↦ v r ((Fintype.equivFin (UpperPair (R r))).symm i)))
    (hξv : ∀ r, IndepFun (fun ω q ↦ ξ r q ω) (fun ω q ↦ v r q ω) (P r))
    (hv_iso : ∀ r (q : UpperPair (R r)), secondMomentMatrix (P r) (v r q) = (D r : ℝ)⁻¹ • 1)
    {C₀ : ℝ} (hv_bdd : ∀ r q, ∀ᵐ ω ∂(P r), ‖WithLp.toLp 2 (v r q ω)‖ ^ 2 ≤ C₀) :
    let _ : ∀ r, Nonempty (Fin (R r) × Fin (D r)) := fun r ↦ ⟨(⟨0, hR_pos r⟩, ⟨0, hD_pos r⟩)⟩
    ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ z : ℂ, η₁ < z.im →
      Tendsto (fun r ↦ ∫ ω, resolventTransform
        ((blockAdjacencyMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω)).spectralMeasure
          (isHermitian_blockAdjacencyMatrix _ _) : Measure ℝ) z ∂(P r))
        atTop (𝓝 (resolventTransform (effectiveMediumMeasure c) z)) := by
  intro _
  obtain ⟨hv_ind_fin, hv_lp_fin, hv_var_fin⟩ :=
    (hasQuadraticFormConcentration_def _ _ _ _).mp hv_conc
  let C₁ : ℝ := max C₀ 1
  have hC₀_le : C₀ ≤ C₁ := le_max_left _ _
  have hC₀_nn : 0 ≤ C₀ := by
    obtain ⟨r₀, hr₀⟩ := (hR.eventually (eventually_ge_atTop 2)).exists
    let q₀ : UpperPair (R r₀) := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Nat.zero_lt_one⟩
    obtain ⟨ω₀, hω₀⟩ := (hv_bdd r₀ q₀).exists; exact (sq_nonneg _).trans hω₀
  have hv4 (r : ℕ) (q : UpperPair (R r)) : MemLp (fun ω ↦ WithLp.toLp 2 (v r q ω)) 4 (P r) := by
    let e := Fintype.equivFin (UpperPair (R r)); simpa [e] using hv_lp_fin r (e q)
  have hv_meas (r : ℕ) (q : UpperPair (R r)) : AEMeasurable (v r q) (P r) :=
    aemeasurable_of_memLp_toLp (hv4 r q)
  have hiv_ind (r : ℕ) : iIndepFun (v r) (P r) := by
    let e := Fintype.equivFin (UpperPair (R r))
    rw [show v r = (fun i ↦ v r (e.symm i)) ∘ e from funext fun q ↦ by simp [e]]
    exact (hv_ind_fin r).precomp (g := e) e.injective
  obtain ⟨η₀, hη₀_pos, hvar_blk⟩ :=
    tendsto_sup_integral_norm_trace_blockCrossCov_mul_inv_blockAdjacencyMatrix
      hR hD hp0 hc hc_lim hξ_meas hiξ hξ_bern hv_conc hξv hv_iso hv_bdd
  let η₁ : ℝ := max (max η₀ 4) (max (24 * C₁) (4 * (c + 1) + 4))
  have hη₁_pos : 0 < η₁ :=
    lt_of_lt_of_le (by norm_num) ((le_max_right η₀ 4).trans (le_max_left _ _))
  refine ⟨η₁, hη₁_pos, fun z hz ↦ ?_⟩
  have hz_η₀ : η₀ ≤ z.im := ((le_max_left η₀ 4).trans (le_max_left _ _)).trans hz.le
  have hz_4 : 4 ≤ z.im := ((le_max_right η₀ 4).trans (le_max_left _ _)).trans hz.le
  have hz_C₁ : 24 * C₁ ≤ z.im := ((le_max_left _ _).trans (le_max_right _ _)).trans hz.le
  have hz_c : 4 * (c + 1) + 4 ≤ z.im := ((le_max_right _ _).trans (le_max_right _ _)).trans hz.le
  have hz_pos : 0 < z.im := lt_of_lt_of_le (by norm_num) hz_4
  simp_rw [← blockCrossCovℂ_def] at hvar_blk
  let V : ℕ → ℝ := fun r ↦ ⨆ (p₀ : Fin (R r)) (q₀ : Fin (R r)),
    ∫ ω, ‖(blockCrossCovℂ (D r) p₀ q₀ *
        ((blockAdjacencyMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω)).map
          Complex.ofReal - z • 1)⁻¹).trace -
      ∫ ω', (blockCrossCovℂ (D r) p₀ q₀ *
        ((blockAdjacencyMatrix (fun q ↦ ξ r q ω') (fun q ↦ v r q ω')).map
          Complex.ofReal - z • 1)⁻¹).trace ∂(P r)‖ ^ 2 ∂(P r)
  have hV_lim : Tendsto V atTop (𝓝 0) := hvar_blk z hz_η₀
  have hV_nonneg (r : ℕ) : 0 ≤ V r :=
    Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  let G : ∀ r, Ω r → Matrix (Fin (R r) × Fin (D r)) (Fin (R r) × Fin (D r)) ℂ := fun r ω ↦
    ((blockAdjacencyMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω)).map Complex.ofReal - z • 1)⁻¹
  let f : ℕ → ℂ := fun r ↦ ((R r : ℂ) * (D r : ℂ))⁻¹ * ∫ ω, (G r ω).trace ∂(P r)
  let f_blk : ∀ r, Fin (R r) → ℂ := fun r q ↦ ∫ ω, (blockCrossCovℂ (D r) q q * G r ω).trace ∂(P r)
  let f_lim : ℂ := resolventTransform (effectiveMediumMeasure c) z
  have hf_eq_res (r : ℕ) :
      (∫ ω, resolventTransform
        ((blockAdjacencyMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω)).spectralMeasure
          (isHermitian_blockAdjacencyMatrix _ _) : Measure ℝ) z ∂(P r)) = f r := by
    have hpt (ω : Ω r) : resolventTransform
        ((blockAdjacencyMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω)).spectralMeasure
          (isHermitian_blockAdjacencyMatrix _ _) : Measure ℝ) z =
        ((R r : ℂ) * (D r : ℂ))⁻¹ * (G r ω).trace := by
      rw [resolventTransform_spectralMeasure_real (hz := hz_pos.ne'), Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
    simp_rw [hpt, integral_const_mul]; rfl
  suffices hlim_f : Tendsto f atTop (𝓝 f_lim) from hlim_f.congr fun r ↦ (hf_eq_res r).symm
  have hf_bdd (r : ℕ) : ‖f r‖ ≤ 1 / 4 :=
    (blockTrace_avg_bounds (hR_pos r) (hD_pos r) (hξ_meas r) (hv_meas r) hz_4).2.2.2
  have hflim_bdd : ‖f_lim‖ ≤ 1 / 4 := by
    have hb := norm_resolventTransform_le (μ := effectiveMediumMeasure c) hz_pos.ne'
    change ‖f_lim‖ ≤ |z.im|⁻¹ * (effectiveMediumMeasure c).real Set.univ at hb
    rw [probReal_univ, mul_one, abs_of_pos hz_pos] at hb
    exact hb.trans (by rw [inv_le_comm₀ hz_pos (by norm_num)]; linarith)
  let ε : ℕ → ℝ := fun r ↦ ⨆ (i : Fin (Fintype.card (UpperPair (R r))))
    (M : {M : Matrix (Fin (D r)) (Fin (D r)) ℝ // ‖M‖ = 1}),
    min 1 (variance (fun ω ↦ v r ((Fintype.equivFin (UpperPair (R r))).symm i) ω ⬝ᵥ
      (M.1 *ᵥ v r ((Fintype.equivFin (UpperPair (R r))).symm i) ω)) (P r))
  have hε_nn (r : ℕ) : 0 ≤ ε r := Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
    le_min zero_le_one (variance_nonneg _ _)
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨N, hN⟩ :=
      (hv_var_fin (min (δ / 2) 1) (lt_min (by positivity) zero_lt_one)).exists_forall_of_atTop
    refine ⟨N, fun r hr ↦ ?_⟩; rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε_nn r)]
    have hle : ε r ≤ δ / 2 := Real.iSup_le (fun i ↦ Real.iSup_le (fun M ↦
      (min_le_right _ _).trans ((hN r hr i M.1 M.2).le.trans (min_le_left _ _)))
      (by positivity)) (by positivity)
    linarith
  let U : ℕ → ℝ := fun r ↦ 2 * ε r + 2 * V r + 2 * (C₁ / (D r : ℝ)) ^ 2
  have hU_nn (r : ℕ) : 0 ≤ U r := by
    dsimp only [U]; have := hε_nn r; have := hV_nonneg r; positivity
  have hD_inv : Tendsto (fun r ↦ C₁ / (D r : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ((tendsto_natCast_atTop_atTop.comp hD).inv_tendsto_atTop).const_mul C₁
  have hU_lim : Tendsto U atTop (𝓝 0) := by
    simpa [U] using ((hε_lim.const_mul 2).add (hV_lim.const_mul 2)).add ((hD_inv.pow 2).const_mul 2)
  let err_pair : ℕ → ℝ := fun r ↦
    4 * Real.sqrt (U r) + 64 * Real.sqrt (40 * U r) + 128 * U r + 18 * (C₁ / (D r : ℝ))
  let err_blk : ℕ → ℝ := fun r ↦ (c + 1) * (err_pair r + 16 * (Real.sqrt (R r))⁻¹)
  have herr_blk_lim : Tendsto err_blk atTop (𝓝 0) := by
    have hR_inv : Tendsto (fun r ↦ (Real.sqrt (R r))⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.comp hR))).congr fun r ↦ by
          simp [Function.comp_apply, Real.sqrt_eq_rpow]
    have hp : Tendsto err_pair atTop (𝓝 0) := by
      simpa [err_pair] using (((hU_lim.sqrt.const_mul 4).add
        ((hU_lim.const_mul 40).sqrt.const_mul 64)).add (hU_lim.const_mul 128)).add
        (hD_inv.const_mul 18)
    simpa [err_blk] using (hp.add (hR_inv.const_mul 16)).const_mul (c + 1)
  obtain ⟨N₀, hN₀⟩ := ((hR.eventually (eventually_ge_atTop 2)).and
    ((hc_lim.eventually (Metric.ball_mem_nhds c zero_lt_one)).and
      ((hv_var_fin 1 zero_lt_one).and (hU_lim.eventually
        (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 16)))))).exists_forall_of_atTop
  have hlim_eq : z * f_lim + 1 = -(c : ℂ) * ((1 - f_lim * f_lim)⁻¹ - 1) := by
    have hrat := resolventTransform_effectiveMediumMeasure_rational_eq hc hz_pos.ne'
    change z * f_lim + 1 = -(c : ℂ) * f_lim ^ 2 / (1 - f_lim ^ 2) at hrat
    have hd := norm_one_sub_mul_ge_half hflim_bdd hflim_bdd
    have hne : 1 - f_lim * f_lim ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [hrat]; apply mul_right_cancel₀ hne
    rw [show 1 - f_lim ^ 2 = 1 - f_lim * f_lim by ring, div_mul_cancel₀ _ hne]
    calc -(c : ℂ) * f_lim ^ 2 = -(c : ℂ) * (1 - (1 - f_lim * f_lim)) := by ring
      _ = -(c : ℂ) * ((1 - f_lim * f_lim)⁻¹ - 1) * (1 - f_lim * f_lim) := by
          rw [mul_assoc, sub_mul, inv_mul_cancel₀ hne, one_mul]
  let α_seq : ℕ → ℂ := fun r ↦ ((R r : ℂ) * (p r : ℂ) / (D r : ℂ)) * (1 - (R r : ℂ)⁻¹)
  have hα_lim : Tendsto α_seq atTop (𝓝 (c : ℂ)) := by
    have hcC : Tendsto (fun r ↦ ((R r : ℂ) * (p r : ℂ) / (D r : ℂ))) atTop (𝓝 (c : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hc_lim).congr fun r ↦ by
        dsimp only [Function.comp_apply]; push_cast; rfl
    have hC : Tendsto (fun r ↦ (R r : ℂ)⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_natCast_atTop_atTop.comp hR).inv_tendsto_atTop))
    simpa [α_seq] using hcC.mul ((tendsto_const_nhds (x := (1 : ℂ))).sub hC)
  have hbound_f : ∀ r ≥ N₀, ‖f r - f_lim‖ ≤ (c + 2) * err_blk r + 3 * ‖α_seq r - (c : ℂ)‖ := by
    intro r hr; obtain ⟨hRr, hcr, hvar1, hU_b⟩ := hN₀ r hr
    have hcr_le : (R r : ℝ) * p r / (D r : ℝ) ≤ c + 1 := by
      rw [Real.dist_eq, abs_lt] at hcr; linarith
    have hU_small : 2 * U r ≤ 1 / 8 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hU_nn r)] at hU_b; linarith
    have hvar_q (a : UpperPair (R r)) (M : Matrix (Fin (D r)) (Fin (D r)) ℝ) (hM : ‖M‖ = 1) :
        variance (fun ω ↦ v r a ω ⬝ᵥ (M *ᵥ v r a ω)) (P r) ≤ ε r := by
      let e := Fintype.equivFin (UpperPair (R r))
      have h1 : variance (fun ω ↦ v r a ω ⬝ᵥ (M *ᵥ v r a ω)) (P r) < 1 := by
        simpa [e] using hvar1 (e a) M hM
      rw [← min_eq_right h1.le]
      let g : Fin (Fintype.card (UpperPair (R r))) →
          {M' : Matrix (Fin (D r)) (Fin (D r)) ℝ // ‖M'‖ = 1} → ℝ :=
        fun i M' ↦ min 1 (variance (fun ω ↦ v r (e.symm i) ω ⬝ᵥ (M'.1 *ᵥ v r (e.symm i) ω)) (P r))
      have hbdd2 (i) : BddAbove (range (g i)) := ⟨1, forall_mem_range.2 fun _ ↦ min_le_left _ _⟩
      have hbdd1 : BddAbove (range fun i ↦ ⨆ M', g i M') :=
        ⟨1, forall_mem_range.2 fun _ ↦ Real.iSup_le (fun _ ↦ min_le_left _ _) zero_le_one⟩
      simpa [e, g] using (le_ciSup (hbdd2 (e a)) ⟨M, hM⟩).trans (le_ciSup hbdd1 (e a))
    have hV_tr (p' q' : Fin (R r)) :
        ∫ ω, ‖(blockCrossCovℂ (D r) p' q' * G r ω).trace -
          ∫ ω', (blockCrossCovℂ (D r) p' q' * G r ω').trace ∂(P r)‖ ^ 2 ∂(P r) ≤ V r := by
      let gV (p₀ q₀ : Fin (R r)) : ℝ := ∫ ω, ‖(blockCrossCovℂ (D r) p₀ q₀ * G r ω).trace -
        ∫ ω', (blockCrossCovℂ (D r) p₀ q₀ * G r ω').trace ∂(P r)‖ ^ 2 ∂(P r)
      exact le_ciSup_of_le (f := fun p₀ ↦ ⨆ q₀, gV p₀ q₀) (Finite.bddAbove_range _) p'
        (le_ciSup (Finite.bddAbove_range (gV p')) q')
    obtain ⟨hΔ_le, hfavg_eq⟩ := blockResolvent_selfConsistent_bound hRr (hD_pos r)
      (hp0 r) hc hC₀_nn hC₀_le (hε_nn r) (hV_nonneg r) hcr_le
      (hξ_meas r) (hiξ r) (hξ_bern r) (hv4 r) (hv_meas r) (hiv_ind r) (hξv r)
      (hv_iso r) (hv_bdd r) hvar_q hz_4 hz_C₁ hz_c hV_tr hU_small
    have hfavg : ‖(z * f r + 1) - (α_seq r - α_seq r * (1 - f r * f r)⁻¹)‖ ≤
        (c + 2) * err_blk r := by
      have hmul := mul_le_mul_of_nonneg_left hΔ_le (by positivity : (0 : ℝ) ≤ 2 * (c + 1))
      dsimp only [f, err_blk, err_pair, U, α_seq] at hfavg_eq hmul ⊢; linarith
    have hsplit : z * (f r - f_lim) = ((z * f r + 1) - (α_seq r - α_seq r * (1 - f r * f r)⁻¹)) -
        (α_seq r - (c : ℂ)) * ((1 - f r * f r)⁻¹ - 1) -
        (c : ℂ) * ((1 - f r * f r)⁻¹ - (1 - f_lim * f_lim)⁻¹) := by
      rw [show z * (f r - f_lim) = (z * f r + 1) - (z * f_lim + 1) by ring, hlim_eq]; ring
    have hinv_b : ‖(1 - f r * f r)⁻¹ - 1‖ ≤ 3 := by
      have hd := norm_one_sub_mul_ge_half (hf_bdd r) (hf_bdd r)
      have hinv1 : ‖(1 - f r * f r)⁻¹‖ ≤ 2 := by
        rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      exact (norm_sub_le _ _).trans (by linarith [norm_one (α := ℂ)])
    have hinv_d : ‖(1 - f r * f r)⁻¹ - (1 - f_lim * f_lim)⁻¹‖ ≤ 2 * ‖f r - f_lim‖ := by
      linarith [norm_inv_one_sub_mul_sub_le (hf_bdd r) (hf_bdd r) hflim_bdd hflim_bdd]
    have hlhs_n : z.im * ‖f r - f_lim‖ ≤ ‖z * (f r - f_lim)‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Complex.abs_im_le_norm z))
        (norm_nonneg _)
    rw [hsplit] at hlhs_n
    have hrhs_n : ‖((z * f r + 1) - (α_seq r - α_seq r * (1 - f r * f r)⁻¹)) -
        (α_seq r - (c : ℂ)) * ((1 - f r * f r)⁻¹ - 1) -
        (c : ℂ) * ((1 - f r * f r)⁻¹ - (1 - f_lim * f_lim)⁻¹)‖ ≤
        (c + 2) * err_blk r + 3 * ‖α_seq r - (c : ℂ)‖ + 2 * c * ‖f r - f_lim‖ := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hfavg ?_)) ?_)
      · rw [norm_mul]; nlinarith [norm_nonneg (α_seq r - (c : ℂ))]
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]; nlinarith
    linarith [mul_le_mul_of_nonneg_right (show 2 * c + 1 ≤ z.im by linarith)
      (norm_nonneg (f r - f_lim))]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim_rhs : Tendsto (fun r ↦ (c + 2) * err_blk r + 3 * ‖α_seq r - (c : ℂ)‖) atTop (𝓝 0) := by
    simpa using (herr_blk_lim.const_mul (c + 2)).add
      ((tendsto_iff_norm_sub_tendsto_zero.mp hα_lim).const_mul 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.mpr ⟨N₀, hbound_f⟩)

/-- **Theorem 1.5 (`Eq. (1.3)`, `main.tex` lines 384–388 and 887–975)**: in the
joint regime `R r → ∞`, `D r → ∞`, `0 ≤ p r ≤ 1`, `(R r : ℝ) * p r / (D r : ℝ) → c` (`0 ≤ c`),
the empirical spectral measures of the sparse block adjacency matrices
`blockAdjacencyMatrix (ξ r · ω) (v r · ω)` converge weakly in probability to the effective-medium
distribution `effectiveMediumMeasure c`. -/
public theorem tendstoWeaklyInProb_blockAdjacencyMatrix {Ω : ℕ → Type*}
    [∀ r, MeasurableSpace (Ω r)] {P : ∀ r, Measure (Ω r)} [∀ r, IsProbabilityMeasure (P r)]
    {R D : ℕ → ℕ} (hR : Tendsto R atTop atTop) (hD : Tendsto D atTop atTop)
    (hR_pos : ∀ r, 1 ≤ R r) (hD_pos : ∀ r, 1 ≤ D r)
    {p : ℕ → ℝ} (hp0 : ∀ r, 0 ≤ p r) (hp1 : ∀ r, p r ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) (hc_lim : Tendsto (fun r ↦ (R r : ℝ) * p r / (D r : ℝ)) atTop (𝓝 c))
    {ξ : ∀ r, UpperPair (R r) → Ω r → ℝ} (hξ_meas : ∀ r q, AEMeasurable (ξ r q) (P r))
    (hiξ : ∀ r, iIndepFun (ξ r) (P r)) (hξ_bern : ∀ r (q : UpperPair (R r)),
      P r (ξ r q ⁻¹' {1}) = ENNReal.ofReal (p r) ∧ ∀ᵐ ω ∂(P r), ξ r q ω ∈ ({0, 1} : Set ℝ))
    {v : ∀ r, UpperPair (R r) → Ω r → Fin (D r) → ℝ} (hv_conc : HasQuadraticFormConcentration P D
      (fun r ↦ Fintype.card (UpperPair (R r)))
      (fun r i ↦ v r ((Fintype.equivFin (UpperPair (R r))).symm i)))
    (hξv : ∀ r, IndepFun (fun ω q ↦ ξ r q ω) (fun ω q ↦ v r q ω) (P r))
    (hv_iso : ∀ r (q : UpperPair (R r)), secondMomentMatrix (P r) (v r q) = (D r : ℝ)⁻¹ • 1)
    {C₀ : ℝ} (hv_bdd : ∀ r q, ∀ᵐ ω ∂(P r), ‖WithLp.toLp 2 (v r q ω)‖ ^ 2 ≤ C₀) :
    let _ : ∀ r, Nonempty (Fin (R r) × Fin (D r)) := fun r ↦ ⟨(⟨0, hR_pos r⟩, ⟨0, hD_pos r⟩)⟩
    TendstoWeaklyInProb P
      (fun r ω ↦ (blockAdjacencyMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω)).spectralMeasure
        (isHermitian_blockAdjacencyMatrix _ _))
      ⟨effectiveMediumMeasure c, inferInstance⟩ := by
  intro _; have _ := hp1
  obtain ⟨hv_ind_fin, hv_lp_fin, _⟩ := (hasQuadraticFormConcentration_def _ _ _ _).mp hv_conc
  have hC₀_le : C₀ ≤ max C₀ 1 := le_max_left _ _
  have hv_meas (r : ℕ) (q : UpperPair (R r)) : AEMeasurable (v r q) (P r) :=
    aemeasurable_of_memLp_toLp (by simpa using hv_lp_fin r (Fintype.equivFin (UpperPair (R r)) q))
  have hiv_ind (r : ℕ) : iIndepFun (v r) (P r) := by
    let e := Fintype.equivFin (UpperPair (R r))
    rw [show v r = (fun i ↦ v r (e.symm i)) ∘ e from funext fun q ↦ by simp [e]]
    exact (hv_ind_fin r).precomp (g := e) e.injective
  have hA_meas (r : ℕ) (i j : Fin (R r) × Fin (D r)) :
      AEMeasurable (fun ω ↦ blockAdjacencyMatrix (ξ r · ω) (v r · ω) i j) (P r) := by
    have hm (q : UpperPair (R r)) :=
      (hξ_meas r q).mul (((measurable_pi_apply i.2).comp_aemeasurable (hv_meas r q)).mul
        ((measurable_pi_apply j.2).comp_aemeasurable (hv_meas r q)))
    simp only [blockAdjacencyMatrix_apply]
    split_ifs <;> [exact hm _; exact hm _; exact aemeasurable_const]
  exact (tendstoWeaklyInProb_spectralMeasure_of_high_im_and_var
    (M := fun r ω ↦ blockAdjacencyMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω))
    (fun r ω ↦ isHermitian_blockAdjacencyMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω))
    hA_meas (μ := effectiveMediumMeasure c)
    (tendsto_integral_resolventTransform_blockAdjacencyMatrix
      hR hD hR_pos hD_pos hp0 hc hc_lim hξ_meas hiξ hξ_bern hv_conc hξv hv_iso hv_bdd)
    (tendsto_variance_resolventTransform_blockAdjacencyMatrix hD hR_pos hD_pos hp0 hc_lim hξ_meas
      hiξ hξ_bern hv_meas hiv_ind hξv fun r q ↦ (hv_bdd r q).mono fun _ h ↦ h.trans hC₀_le)).2.2.2

end BlockAdjacencyLimit

end Papers.arxiv_2103_03204
