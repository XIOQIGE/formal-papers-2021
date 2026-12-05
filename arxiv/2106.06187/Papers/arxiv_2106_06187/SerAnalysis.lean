module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Uday, Abhinav Kumar, L. Natarajan,
   "Non-orthogonal Multiple Access for Multi-cell Indoor VLC", arXiv:2106.06187 (v1),
   https://arxiv.org/abs/2106.06187. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06187.DecodingAndVoronoi

import TauCeti.Probability.Distributions.Gaussian.Cdf
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Symbol Error Rate of Cell-Edge User (Theorem 1) and Cell-Center Bounds (Remark 1)

This module formalizes the Appendix decision-boundary analysis ($\gamma$, $\rho^+$, $\rho^-$),
the closed-form symbol error rate (SER) expression $P_{SER_2}$ for the cell-edge user $U_2$
under SIC decoding (**Theorem 1**), its high-SNR convergence to zero under the zero-BER
constellation constraint, and the zero-error-propagation PAM SER formulas for $U_1$ and $U_3$
(**Remark 1**) from Section III.3 and the Appendix of Uday, Kumar, and Natarajan
(`arXiv:2106.06187v1`).

## Main declarations

- `Papers.arxiv_2106_06187.decisionMidpointGamma`, `rhoPlus`, and `rhoMinus`: Appendix decision
  midpoint $\gamma$ and noise-shifted decision boundaries $\rho^\pm(u_1, u_3)$ (Eqs. (12)–(15)).
- `Papers.arxiv_2106_06187.serU2Analytical` and `serU2Operational`: closed-form and
  Gaussian-measure SER of $U_2$.
- `Papers.arxiv_2106_06187.theorem1_ser_u2_sic`: proof of **Theorem 1**
  (`serU2Operational alloc ch σ₂ = serU2Analytical alloc ch hη₂ σ₂`).
- `Papers.arxiv_2106_06187.tendsto_serU2Analytical_highSNR`: high-SNR asymptotic vanishing
  $P_{SER_2} \to 0$ as $\sigma_2 \to 0^+$ under `ZeroBerDeltaCondition`.
- `Papers.arxiv_2106_06187.remark1_ser_u1_no_error_prop` and `remark1_ser_u3_no_error_prop`:
  **Remark 1** exact genie-aided zero-error-propagation PAM SER identities (see
  `Remark1Bounds.lean` for the strict lower-bound inequalities under SIC error propagation).

## Source correspondence

- `bare_jrnl_comsoc.tex` (Section III.3, lines 282–347, Theorem 1
  `\label{ser_u2}`, Remark 1 `\label{ser_u1,ser_u3}`; Appendix, lines 413–437,
  `\label{proof_eq1}`–`\label{proof_eq4}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open PaperLib
open scoped NNReal Topology

namespace Papers.arxiv_2106_06187

/-! ### Appendix decision boundaries and Theorem 1 -/

/-- Noiseless decision-boundary half-spacing $\gamma$ between consecutive $U_2$ signal levels
from Eqs. (12)–(13):
$\gamma = \frac{1}{2}|\widetilde{P_{1,2}^2} - \widetilde{P_{1,2}^1}| h_{21} +
\frac{1}{2}|\widetilde{P_{2,2}^2} - \widetilde{P_{2,2}^1}| h_{22}$. -/
def decisionMidpointGamma {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) (hη₂ : 1 ≤ η₂) : ℝ :=
  have h1 : 1 < 2 ^ η₂ := Nat.one_lt_two_pow (by omega)
  (1 / 2) * |alloc.p12.power ⟨1, h1⟩ - alloc.p12.power ⟨0, Nat.two_pow_pos η₂⟩| * ch.h21 +
    (1 / 2) * |alloc.p22.power ⟨1, h1⟩ - alloc.p22.power ⟨0, Nat.two_pow_pos η₂⟩| * ch.h22

/-- Upper decision boundary distance $\rho^+(u_1, u_3)$ from Eq. (14) and
Theorem 1:
$\rho^+(u_1, u_3) = \gamma - (h_{21} \widetilde{P_{1,1}^{u_1}} +
h_{22} \widetilde{P_{2,3}^{u_3}})$. -/
def rhoPlus {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) (hη₂ : 1 ≤ η₂) (u₁ : Fin (2 ^ η₁)) (u₃ : Fin (2 ^ η₃)) : ℝ :=
  decisionMidpointGamma alloc ch hη₂ - (ch.h21 * alloc.p11.power u₁ + ch.h22 * alloc.p23.power u₃)

/-- Lower decision boundary distance $\rho^-(u_1, u_3)$ from Eq. (15) and
Theorem 1:
$\rho^-(u_1, u_3) = \gamma + (h_{21} \widetilde{P_{1,1}^{u_1}} +
h_{22} \widetilde{P_{2,3}^{u_3}})$. -/
def rhoMinus {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) (hη₂ : 1 ≤ η₂) (u₁ : Fin (2 ^ η₁)) (u₃ : Fin (2 ^ η₃)) : ℝ :=
  decisionMidpointGamma alloc ch hη₂ + (ch.h21 * alloc.p11.power u₁ + ch.h22 * alloc.p23.power u₃)

/-- Analytical SER expression $P_{SER_2}$ of $U_2$ using SIC-based decoding from Theorem 1:
$P_{SER_2} = \left(1 - \frac{1}{2^{\eta_2}}\right) \frac{1}{2^{\eta_1 + \eta_3}}
\sum_{u_1=1}^{2^{\eta_1}} \sum_{u_3=1}^{2^{\eta_3}}
\left\{ Q\left(\frac{\rho^+(u_1, u_3)}{\sigma_2}\right) +
Q\left(\frac{\rho^-(u_1, u_3)}{\sigma_2}\right) \right\}$. -/
def serU2Analytical {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) (hη₂ : 1 ≤ η₂) (σ₂ : ℝ) : ℝ :=
  (1 - 1 / ((2 ^ η₂ : ℕ) : ℝ)) * (1 / ((2 ^ (η₁ + η₃) : ℕ) : ℝ)) *
    ∑ u₁ : Fin (2 ^ η₁), ∑ u₃ : Fin (2 ^ η₃),
      (InformationTheory.qFunc (rhoPlus alloc ch hη₂ u₁ u₃ / σ₂) +
        InformationTheory.qFunc (rhoMinus alloc ch hη₂ u₁ u₃ / σ₂))

/-- Operational symbol error rate of $U_2$ under SIC-based nearest-neighbor decoding and AWGN
$n_2 \sim \mathcal{N}(0, \sigma_2^2)$ averaged uniformly over all transmitted symbol triples
$(u_1, u_2, u_3) \in \mathcal{U}_1 \times \mathcal{U}_2 \times \mathcal{U}_3$. -/
def serU2Operational {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) (σ₂ : ℝ) : ℝ :=
  (1 / ((2 ^ (η₁ + η₂ + η₃) : ℕ) : ℝ)) *
    ∑ u₁ : Fin (2 ^ η₁), ∑ u₂ : Fin (2 ^ η₂), ∑ u₃ : Fin (2 ^ η₃),
      (ProbabilityTheory.gaussianReal 0 ⟨σ₂ ^ 2, sq_nonneg σ₂⟩).real
        {n₂ : ℝ | sicDecodeU2 alloc ch (rxSignalU2 alloc ch u₁ u₂ u₃ n₂) ≠ u₂}

/-- Under Eq. (2) and $h_{21}, h_{22} > 0$, the consecutive $U_2$ signal spacing equals
$2\gamma > 0$ (Appendix Eqs. (12)–(13)). -/
theorem decisionMidpointGamma_eq {η₁ η₂ η₃ : ℕ} {alloc : MultiCellNomaAllocation η₁ η₂ η₃}
    {ch : TwoCellVlcChannel} {lam1 lam12 lam22 lam3 : ℝ}
    (hord : IsOrderedAllocation alloc lam1 lam12 lam22 lam3)
    (hh21 : 0 < ch.h21) (hh22 : 0 < ch.h22) (hη₂ : 1 ≤ η₂) :
    decisionMidpointGamma alloc ch hη₂ = (lam12 * ch.h21 + lam22 * ch.h22) / 2 ∧
      0 < decisionMidpointGamma alloc ch hη₂ := by
  have h1 : 1 < 2 ^ η₂ := Nat.one_lt_two_pow (by omega)
  have ha := alloc.p12.abs_sub_succ_of_isUniformlySpaced hord.2.1 0 h1
  have hb := alloc.p22.abs_sub_succ_of_isUniformlySpaced hord.2.2.1 0 h1
  rw [abs_sub_comm] at ha hb
  unfold decisionMidpointGamma
  dsimp only
  rw [ha, hb]
  refine ⟨by ring, ?_⟩
  have := hord.2.1.1
  have := hord.2.2.1.1
  positivity

/-- **Theorem 1** (`\label{ser_u2}`, lines 311–334 & Appendix lines 414–437): for any ordered
constellations satisfying Eq. (2), positive channel gains $h_{21}, h_{22} > 0$, spectral
efficiency $\eta_2 \ge 1$, and AWGN standard deviation $\sigma_2 > 0$, the operational SER of
$U_2$ using SIC-based decoding equals the closed-form analytical expression `serU2Analytical`. -/
theorem theorem1_ser_u2_sic {η₁ η₂ η₃ : ℕ} {alloc : MultiCellNomaAllocation η₁ η₂ η₃}
    {ch : TwoCellVlcChannel} {lam1 lam12 lam22 lam3 σ₂ : ℝ}
    (hord : IsOrderedAllocation alloc lam1 lam12 lam22 lam3)
    (hh21 : 0 < ch.h21) (hh22 : 0 < ch.h22) (hη₂ : 1 ≤ η₂) (hσ₂ : 0 < σ₂) :
    serU2Operational alloc ch σ₂ = serU2Analytical alloc ch hη₂ σ₂ := by
  set M₂ := 2 ^ η₂
  have hM₂ : 2 ≤ M₂ := Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega))
  set γ := decisionMidpointGamma alloc ch hη₂
  have ⟨hγ_eq, hγ_pos⟩ := decisionMidpointGamma_eq hord hh21 hh22 hη₂
  set d := 2 * γ
  have hd_pos : 0 < d := by positivity
  set f : Fin M₂ → ℝ := fun v₂ ↦ ch.h21 * alloc.p12.power v₂ + ch.h22 * alloc.p22.power v₂
  have hf_prog : ∀ v₂ : Fin M₂, f v₂ = f ⟨0, by omega⟩ + (v₂.1 : ℝ) * d := by
    intro v₂
    dsimp only [f, d, γ]
    rw [alloc.p12.power_eq_of_isUniformlySpaced hord.2.1 v₂,
      alloc.p22.power_eq_of_isUniformlySpaced hord.2.2.1 v₂, hγ_eq]
    ring
  have hv : (⟨σ₂ ^ 2, sq_nonneg σ₂⟩ : ℝ≥0) ≠ 0 := by
    simp [ne_of_gt (sq_pos_of_pos hσ₂)]
  set μ := ProbabilityTheory.gaussianReal 0 ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  have hcond (u₁ : Fin (2 ^ η₁)) (u₃ : Fin (2 ^ η₃)) :
      (∑ u₂ : Fin M₂,
        μ.real {n₂ : ℝ | sicDecodeU2 alloc ch (rxSignalU2 alloc ch u₁ u₂ u₃ n₂) ≠ u₂}) =
      (((M₂ - 1 : ℕ) : ℝ)) *
        (InformationTheory.qFunc (rhoPlus alloc ch hη₂ u₁ u₃ / σ₂) +
          InformationTheory.qFunc (rhoMinus alloc ch hη₂ u₁ u₃ / σ₂)) := by
    set interf := ch.h21 * alloc.p11.power u₁ + ch.h22 * alloc.p23.power u₃
    have hrp : rhoPlus alloc ch hη₂ u₁ u₃ = γ - interf := rfl
    have hrm : rhoMinus alloc ch hη₂ u₁ u₃ = γ + interf := rfl
    have hmeas_zero :
        μ.real {n₂ : ℝ | sicDecodeU2 alloc ch (rxSignalU2 alloc ch u₁ ⟨0, by omega⟩ u₃ n₂) ≠
          ⟨0, by omega⟩} = InformationTheory.qFunc (rhoPlus alloc ch hη₂ u₁ u₃ / σ₂) := by
      have hsub : {n₂ : ℝ | sicDecodeU2 alloc ch (rxSignalU2 alloc ch u₁ ⟨0, by omega⟩ u₃ n₂) ≠
          ⟨0, by omega⟩} = Set.Ioi (rhoPlus alloc ch hη₂ u₁ u₃) ∪
          ({n₂ : ℝ | sicDecodeU2 alloc ch (rxSignalU2 alloc ch u₁ ⟨0, by omega⟩ u₃ n₂) ≠
            ⟨0, by omega⟩ ∧ n₂ ∉ Set.Ioi (rhoPlus alloc ch hη₂ u₁ u₃)} : Set ℝ) := by
        ext n₂
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ioi]
        constructor
        · intro hne
          by_cases hgt : rhoPlus alloc ch hη₂ u₁ u₃ < n₂
          · exact Or.inl hgt
          · exact Or.inr ⟨hne, hgt⟩
        · rintro (hgt | ⟨hne, _⟩)
          · have hy : f ⟨0, by omega⟩ + d / 2 < rxSignalU2 alloc ch u₁ ⟨0, by omega⟩ u₃ n₂ := by
              rw [rxSignalU2_decomp, u2Signal_def]
              dsimp only [f, d]
              linarith
            exact (pam_nearestIndex_zero_iff hM₂ hd_pos hf_prog _).2 hy
          · exact hne
      have hfin : ({n₂ : ℝ | sicDecodeU2 alloc ch (rxSignalU2 alloc ch u₁ ⟨0, by omega⟩ u₃ n₂) ≠
          ⟨0, by omega⟩ ∧ n₂ ∉ Set.Ioi (rhoPlus alloc ch hη₂ u₁ u₃)} : Set ℝ).Finite := by
        refine (Set.finite_singleton (rhoPlus alloc ch hη₂ u₁ u₃)).subset fun n₂ hn ↦ ?_
        simp only [Set.mem_ofPred_eq, Set.mem_Ioi, not_lt, Set.mem_singleton_iff] at hn ⊢
        by_contra hne
        have hlt : n₂ < rhoPlus alloc ch hη₂ u₁ u₃ := lt_of_le_of_ne hn.2 hne
        have hy : rxSignalU2 alloc ch u₁ ⟨0, by omega⟩ u₃ n₂ < f ⟨0, by omega⟩ + d / 2 := by
          rw [rxSignalU2_decomp, u2Signal_def]
          dsimp only [f, d]
          linarith
        exact hn.1 ((pam_nearestIndex_zero_iff hM₂ hd_pos hf_prog _).1 hy)
      rw [gaussianReal_real_eq_of_union_finite hv hsub hfin,
        gaussianReal_real_Ioi_eq_qFunc hσ₂]
    have hmeas_last :
        μ.real {n₂ : ℝ | sicDecodeU2 alloc ch (rxSignalU2 alloc ch u₁ ⟨M₂ - 1, by omega⟩ u₃ n₂) ≠
          ⟨M₂ - 1, by omega⟩} = InformationTheory.qFunc (rhoMinus alloc ch hη₂ u₁ u₃ / σ₂) := by
      have hsub : {n₂ : ℝ | sicDecodeU2 alloc ch
          (rxSignalU2 alloc ch u₁ ⟨M₂ - 1, by omega⟩ u₃ n₂) ≠ ⟨M₂ - 1, by omega⟩} =
          Set.Iio (-rhoMinus alloc ch hη₂ u₁ u₃) ∪
          ({n₂ : ℝ | sicDecodeU2 alloc ch (rxSignalU2 alloc ch u₁ ⟨M₂ - 1, by omega⟩ u₃ n₂) ≠
            ⟨M₂ - 1, by omega⟩ ∧ n₂ ∉ Set.Iio (-rhoMinus alloc ch hη₂ u₁ u₃)} : Set ℝ) := by
        ext n₂
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Iio]
        constructor
        · intro hne
          by_cases hlt : n₂ < -rhoMinus alloc ch hη₂ u₁ u₃
          · exact Or.inl hlt
          · exact Or.inr ⟨hne, hlt⟩
        · rintro (hlt | ⟨hne, _⟩)
          · have hy : rxSignalU2 alloc ch u₁ ⟨M₂ - 1, by omega⟩ u₃ n₂ <
                f ⟨M₂ - 1, by omega⟩ - d / 2 := by
              rw [rxSignalU2_decomp, u2Signal_def]
              dsimp only [f, d]
              linarith
            exact (pam_nearestIndex_last_iff hM₂ hd_pos hf_prog _).2 hy
          · exact hne
      have hfin : ({n₂ : ℝ | sicDecodeU2 alloc ch
          (rxSignalU2 alloc ch u₁ ⟨M₂ - 1, by omega⟩ u₃ n₂) ≠ ⟨M₂ - 1, by omega⟩ ∧
          n₂ ∉ Set.Iio (-rhoMinus alloc ch hη₂ u₁ u₃)} : Set ℝ).Finite := by
        refine (Set.finite_singleton (-rhoMinus alloc ch hη₂ u₁ u₃)).subset fun n₂ hn ↦ ?_
        simp only [Set.mem_ofPred_eq, Set.mem_Iio, not_lt, Set.mem_singleton_iff] at hn ⊢
        by_contra hne
        have hgt : -rhoMinus alloc ch hη₂ u₁ u₃ < n₂ := lt_of_le_of_ne hn.2 (Ne.symm hne)
        have hy : f ⟨M₂ - 1, by omega⟩ - d / 2 <
            rxSignalU2 alloc ch u₁ ⟨M₂ - 1, by omega⟩ u₃ n₂ := by
          rw [rxSignalU2_decomp, u2Signal_def]
          dsimp only [f, d]
          linarith
        exact hn.1 ((pam_nearestIndex_last_iff hM₂ hd_pos hf_prog _).1 hy)
      rw [gaussianReal_real_eq_of_union_finite hv hsub hfin,
        gaussianReal_real_Iio_neg_eq_qFunc hσ₂]
    have hmeas_int (u₂ : Fin M₂) (hu0 : 0 < u₂.1) (hum : u₂.1 + 1 < M₂) :
        μ.real {n₂ : ℝ | sicDecodeU2 alloc ch (rxSignalU2 alloc ch u₁ u₂ u₃ n₂) ≠ u₂} =
          InformationTheory.qFunc (rhoPlus alloc ch hη₂ u₁ u₃ / σ₂) +
            InformationTheory.qFunc (rhoMinus alloc ch hη₂ u₁ u₃ / σ₂) := by
      have hsub : {n₂ : ℝ | sicDecodeU2 alloc ch (rxSignalU2 alloc ch u₁ u₂ u₃ n₂) ≠ u₂} =
          {n₂ : ℝ | n₂ < -rhoMinus alloc ch hη₂ u₁ u₃ ∨ rhoPlus alloc ch hη₂ u₁ u₃ < n₂} ∪
          ({n₂ : ℝ | sicDecodeU2 alloc ch (rxSignalU2 alloc ch u₁ u₂ u₃ n₂) ≠ u₂ ∧
            n₂ ∉ {n₂ : ℝ | n₂ < -rhoMinus alloc ch hη₂ u₁ u₃ ∨
              rhoPlus alloc ch hη₂ u₁ u₃ < n₂}} : Set ℝ) := by
        ext n₂
        simp only [Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · intro hne
          by_cases hor : n₂ < -rhoMinus alloc ch hη₂ u₁ u₃ ∨ rhoPlus alloc ch hη₂ u₁ u₃ < n₂
          · exact Or.inl hor
          · exact Or.inr ⟨hne, hor⟩
        · rintro (hor | ⟨hne, _⟩)
          · have hy : rxSignalU2 alloc ch u₁ u₂ u₃ n₂ < f u₂ - d / 2 ∨
                f u₂ + d / 2 < rxSignalU2 alloc ch u₁ u₂ u₃ n₂ := by
              rw [rxSignalU2_decomp, u2Signal_def]
              dsimp only [f, d]
              rcases hor with h1 | h2 <;> [left; right] <;> linarith
            exact (pam_nearestIndex_interior_iff hM₂ hd_pos hf_prog u₂ hu0 hum _).2 hy
          · exact hne
      have hfin : ({n₂ : ℝ | sicDecodeU2 alloc ch (rxSignalU2 alloc ch u₁ u₂ u₃ n₂) ≠ u₂ ∧
          n₂ ∉ {n₂ : ℝ | n₂ < -rhoMinus alloc ch hη₂ u₁ u₃ ∨
            rhoPlus alloc ch hη₂ u₁ u₃ < n₂}} : Set ℝ).Finite := by
        refine (({-rhoMinus alloc ch hη₂ u₁ u₃,
          rhoPlus alloc ch hη₂ u₁ u₃} : Set ℝ).toFinite).subset fun n₂ hn ↦ ?_
        simp only [Set.mem_ofPred_eq, not_or, not_lt, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hn ⊢
        by_contra hne
        push Not at hne
        have hlo : -rhoMinus alloc ch hη₂ u₁ u₃ < n₂ := lt_of_le_of_ne hn.2.1 (Ne.symm hne.1)
        have hhi : n₂ < rhoPlus alloc ch hη₂ u₁ u₃ := lt_of_le_of_ne hn.2.2 hne.2
        have hy : f u₂ - d / 2 < rxSignalU2 alloc ch u₁ u₂ u₃ n₂ ∧
            rxSignalU2 alloc ch u₁ u₂ u₃ n₂ < f u₂ + d / 2 := by
          rw [rxSignalU2_decomp, u2Signal_def]
          dsimp only [f, d]
          constructor <;> linarith
        exact hn.1 ((pam_nearestIndex_interior_iff hM₂ hd_pos hf_prog u₂ hu0 hum _).1 hy)
      rw [gaussianReal_real_eq_of_union_finite hv hsub hfin]
      exact gaussianReal_real_union_tails_eq_qFunc hσ₂ (by linarith)
    have hsplit := Fin.sum_univ_eq_sum_range
      (fun k ↦ if hk : k < M₂ then
        μ.real {n₂ : ℝ | sicDecodeU2 alloc ch (rxSignalU2 alloc ch u₁ ⟨k, hk⟩ u₃ n₂) ≠ ⟨k, hk⟩}
      else 0) M₂
    have hsum_fin : (∑ u₂ : Fin M₂,
        μ.real {n₂ : ℝ | sicDecodeU2 alloc ch (rxSignalU2 alloc ch u₁ u₂ u₃ n₂) ≠ u₂}) =
        ∑ k ∈ Finset.range M₂,
          if hk : k < M₂ then
            μ.real {n₂ : ℝ | sicDecodeU2 alloc ch (rxSignalU2 alloc ch u₁ ⟨k, hk⟩ u₃ n₂) ≠ ⟨k, hk⟩}
          else 0 := by
      rw [← hsplit]
      exact Finset.sum_congr rfl fun u₂ _ ↦ by simp [u₂.2]
    rw [hsum_fin]
    conv_lhs =>
      arg 1
      rw [show M₂ = (M₂ - 1) + 1 by omega]
    rw [Finset.sum_range_succ]
    conv_lhs =>
      arg 1
      arg 1
      rw [show M₂ - 1 = (M₂ - 2) + 1 by omega]
    rw [Finset.sum_range_succ', dite_eq_left (by omega), dite_eq_left (by omega),
      hmeas_last, hmeas_zero]
    have hconst : ∑ _x ∈ Finset.range (M₂ - 2),
        (InformationTheory.qFunc (rhoPlus alloc ch hη₂ u₁ u₃ / σ₂) +
          InformationTheory.qFunc (rhoMinus alloc ch hη₂ u₁ u₃ / σ₂)) =
        ((M₂ - 2 : ℕ) : ℝ) *
          (InformationTheory.qFunc (rhoPlus alloc ch hη₂ u₁ u₃ / σ₂) +
            InformationTheory.qFunc (rhoMinus alloc ch hη₂ u₁ u₃ / σ₂)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hmid : (∑ x ∈ Finset.range (M₂ - 2),
        if hk : x + 1 < M₂ then
          μ.real {n₂ : ℝ | sicDecodeU2 alloc ch
            (rxSignalU2 alloc ch u₁ ⟨x + 1, hk⟩ u₃ n₂) ≠ ⟨x + 1, hk⟩}
        else 0) =
        ((M₂ - 2 : ℕ) : ℝ) *
          (InformationTheory.qFunc (rhoPlus alloc ch hη₂ u₁ u₃ / σ₂) +
            InformationTheory.qFunc (rhoMinus alloc ch hη₂ u₁ u₃ / σ₂)) := by
      rw [← hconst]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxlt : x < M₂ - 2 := Finset.mem_range.mp hx
      have hk : x + 1 < M₂ := by omega
      rw [dite_eq_left hk]
      exact hmeas_int ⟨x + 1, hk⟩ (by dsimp only; omega) (by dsimp only; omega)
    rw [hmid]
    have hcast : (((M₂ - 2 : ℕ) : ℝ)) + 1 = (((M₂ - 1 : ℕ) : ℝ)) := by
      have : (M₂ - 2) + 1 = M₂ - 1 := by omega
      rw [← this, Nat.cast_add, Nat.cast_one]
    rw [← hcast]
    ring
  unfold serU2Operational serU2Analytical
  have hrearrange :
      (∑ u₁ : Fin (2 ^ η₁), ∑ u₂ : Fin (2 ^ η₂), ∑ u₃ : Fin (2 ^ η₃),
        μ.real {n₂ : ℝ | sicDecodeU2 alloc ch (rxSignalU2 alloc ch u₁ u₂ u₃ n₂) ≠ u₂}) =
      ∑ u₁ : Fin (2 ^ η₁), ∑ u₃ : Fin (2 ^ η₃), ∑ u₂ : Fin M₂,
        μ.real {n₂ : ℝ | sicDecodeU2 alloc ch (rxSignalU2 alloc ch u₁ u₂ u₃ n₂) ≠ u₂} :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hrearrange]
  simp_rw [hcond, ← Finset.mul_sum]
  have hM₂_ne : ((2 ^ η₂ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos η₂).ne'
  have hM₂_sub : (((M₂ - 1 : ℕ) : ℝ)) / ((2 ^ η₂ : ℕ) : ℝ) = 1 - 1 / ((2 ^ η₂ : ℕ) : ℝ) := by
    have h1 : 1 ≤ M₂ := by omega
    rw [Nat.cast_sub h1, Nat.cast_one, sub_div, div_self hM₂_ne]
  have hpow_split : ((2 ^ (η₁ + η₂ + η₃) : ℕ) : ℝ) =
      ((2 ^ η₂ : ℕ) : ℝ) * ((2 ^ (η₁ + η₃) : ℕ) : ℝ) := by
    have : η₁ + η₂ + η₃ = η₂ + (η₁ + η₃) := by omega
    rw [this, pow_add, Nat.cast_mul]
  rw [hpow_split, ← hM₂_sub]
  ring

/-! ### High-SNR behavior of $P_{SER_2}$ under the zero-BER condition (Section IV, line 376) -/

/-- Under the zero-BER condition (`ZeroBerDeltaCondition`), $\rho^+(u_1, u_3) > 0$ and
$\rho^-(u_1, u_3) > 0$ for every pair $(u_1, u_3)$. -/
theorem rhoPlus_pos_of_zeroBerDelta {η₁ η₂ η₃ : ℕ} {alloc : MultiCellNomaAllocation η₁ η₂ η₃}
    {ch : TwoCellVlcChannel} {lam1 lam12 lam22 lam3 : ℝ}
    (hord : IsOrderedAllocation alloc lam1 lam12 lam22 lam3)
    (hpos : IsPositiveAllocation alloc)
    (hh21 : 0 < ch.h21) (hh22 : 0 < ch.h22) (hη₂ : 1 ≤ η₂)
    (hber : ZeroBerDeltaCondition alloc ch)
    (u₁ : Fin (2 ^ η₁)) (u₃ : Fin (2 ^ η₃)) :
    0 < rhoPlus alloc ch hη₂ u₁ u₃ ∧ 0 < rhoMinus alloc ch hη₂ u₁ u₃ := by
  have h1 : 1 < 2 ^ η₂ := Nat.one_lt_two_pow (by omega)
  have ⟨hγ_eq, _⟩ := decisionMidpointGamma_eq hord hh21 hh22 hη₂
  have hstep := hber 0 h1
  rw [u2Signal_def, u2Signal_def, u2MaxInterference_def] at hstep
  have hs1 := hord.2.1.2 0 h1
  have hs2 := hord.2.2.1.2 0 h1
  have hmax1 := alloc.p11.le_last_of_isUniformlySpaced hord.1 u₁
  have hmax3 := alloc.p23.le_last_of_isUniformlySpaced hord.2.2.2 u₃
  have h2γ : 2 * decisionMidpointGamma alloc ch hη₂ =
      (alloc.p12.power ⟨0 + 1, h1⟩ * ch.h21 + alloc.p22.power ⟨0 + 1, h1⟩ * ch.h22) -
        (alloc.p12.power ⟨0, Nat.two_pow_pos η₂⟩ * ch.h21 +
          alloc.p22.power ⟨0, Nat.two_pow_pos η₂⟩ * ch.h22) := by
    rw [hγ_eq, ← hs1, ← hs2]
    ring
  have hinterf_pos : 0 < ch.h21 * alloc.p11.power u₁ + ch.h22 * alloc.p23.power u₃ := by
    have := hpos.1 u₁
    have := hpos.2.2.2 u₃
    positivity
  unfold rhoPlus rhoMinus
  refine ⟨by nlinarith, by linarith⟩

/-- Helper: finite sums of real functions tending to zero also tend to zero. -/
private theorem tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, Filter.Tendsto (g i) (𝓝[>] 0) (nhds 0)) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, g i x) (𝓝[>] 0) (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

/-- When the zero-BER condition holds, $P_{SER_2} \to 0$ as the AWGN noise $\sigma_2 \to 0^+$
(high transmit SNR). -/
theorem tendsto_serU2Analytical_highSNR {η₁ η₂ η₃ : ℕ} {alloc : MultiCellNomaAllocation η₁ η₂ η₃}
    {ch : TwoCellVlcChannel} {lam1 lam12 lam22 lam3 : ℝ}
    (hord : IsOrderedAllocation alloc lam1 lam12 lam22 lam3)
    (hpos : IsPositiveAllocation alloc)
    (hh21 : 0 < ch.h21) (hh22 : 0 < ch.h22) (hη₂ : 1 ≤ η₂)
    (hber : ZeroBerDeltaCondition alloc ch) :
    Filter.Tendsto (serU2Analytical alloc ch hη₂) (𝓝[>] 0) (nhds 0) := by
  have hterm (u₁ : Fin (2 ^ η₁)) (u₃ : Fin (2 ^ η₃)) :
      Filter.Tendsto (fun σ₂ : ℝ ↦
        InformationTheory.qFunc (rhoPlus alloc ch hη₂ u₁ u₃ / σ₂) +
          InformationTheory.qFunc (rhoMinus alloc ch hη₂ u₁ u₃ / σ₂)) (𝓝[>] 0) (nhds 0) := by
    obtain ⟨hrp, hrm⟩ := rhoPlus_pos_of_zeroBerDelta hord hpos hh21 hh22 hη₂ hber u₁ u₃
    have hp_lim : Filter.Tendsto (fun σ₂ : ℝ ↦ rhoPlus alloc ch hη₂ u₁ u₃ / σ₂)
        (𝓝[>] 0) Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hrp tendsto_inv_nhdsGT_zero
    have hm_lim : Filter.Tendsto (fun σ₂ : ℝ ↦ rhoMinus alloc ch hη₂ u₁ u₃ / σ₂)
        (𝓝[>] 0) Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hrm tendsto_inv_nhdsGT_zero
    simpa using (InformationTheory.tendsto_qFunc_atTop.comp hp_lim).add
      (InformationTheory.tendsto_qFunc_atTop.comp hm_lim)
  unfold serU2Analytical
  have hsum : Filter.Tendsto (fun σ₂ : ℝ ↦
      ∑ u₁ : Fin (2 ^ η₁), ∑ u₃ : Fin (2 ^ η₃),
        (InformationTheory.qFunc (rhoPlus alloc ch hη₂ u₁ u₃ / σ₂) +
          InformationTheory.qFunc (rhoMinus alloc ch hη₂ u₁ u₃ / σ₂))) (𝓝[>] 0) (nhds 0) :=
    tendsto_finset_sum_zero Finset.univ _ fun u₁ _ ↦
      tendsto_finset_sum_zero Finset.univ _ fun u₃ _ ↦ hterm u₁ u₃
  simpa using tendsto_const_nhds.mul hsum

/-! ### Remark 1: Genie-aided PAM SER and strict lower bound for $U_1$ and $U_3$ -/

/-- Conventional $2^\eta$-ary PAM symbol error rate expression from Remark 1 (lines 339, 344):
$2\left(1 - \frac{1}{2^\eta}\right) Q\left(\frac{\Delta P \cdot h}{2\sigma}\right)$. -/
def pamSerAnalytical (η : ℕ) (step hGain σ : ℝ) : ℝ :=
  2 * (1 - 1 / ((2 ^ η : ℕ) : ℝ)) * InformationTheory.qFunc (step * hGain / (2 * σ))

/-- Operational SER of $U_1$ under perfect SIC of $U_2$ (zero error propagation, Remark 1). -/
def serU1NoErrorPropOperational {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) (σ₁ : ℝ) : ℝ :=
  (1 / ((2 ^ η₁ : ℕ) : ℝ)) *
    ∑ u₁ : Fin (2 ^ η₁),
      (ProbabilityTheory.gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩).real
        {n₁ : ℝ | nearestIndex (Nat.two_pow_pos η₁) (fun v₁ ↦ ch.h11 * alloc.p11.power v₁)
          (ch.h11 * alloc.p11.power u₁ + n₁) ≠ u₁}

/-- Operational SER of $U_3$ under perfect SIC of $U_2$ (zero error propagation, Remark 1). -/
def serU3NoErrorPropOperational {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) (σ₃ : ℝ) : ℝ :=
  (1 / ((2 ^ η₃ : ℕ) : ℝ)) *
    ∑ u₃ : Fin (2 ^ η₃),
      (ProbabilityTheory.gaussianReal 0 ⟨σ₃ ^ 2, sq_nonneg σ₃⟩).real
        {n₃ : ℝ | nearestIndex (Nat.two_pow_pos η₃) (fun v₃ ↦ ch.h32 * alloc.p23.power v₃)
          (ch.h32 * alloc.p23.power u₃ + n₃) ≠ u₃}

/-- Definitional unfolding of `serU3NoErrorPropOperational`. -/
theorem serU3NoErrorPropOperational_def {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) (σ₃ : ℝ) :
    serU3NoErrorPropOperational alloc ch σ₃ =
      (1 / ((2 ^ η₃ : ℕ) : ℝ)) *
        ∑ u₃ : Fin (2 ^ η₃),
          (ProbabilityTheory.gaussianReal 0 ⟨σ₃ ^ 2, sq_nonneg σ₃⟩).real
            {n₃ : ℝ | nearestIndex (Nat.two_pow_pos η₃) (fun v₃ ↦ ch.h32 * alloc.p23.power v₃)
              (ch.h32 * alloc.p23.power u₃ + n₃) ≠ u₃} :=
  rfl

/-- Operational SER of $U_1$ under actual two-stage SIC decoding (`sicDecodeU1`). -/
def serU1SicOperational {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) (σ₁ : ℝ) : ℝ :=
  (1 / ((2 ^ (η₁ + η₂) : ℕ) : ℝ)) *
    ∑ u₁ : Fin (2 ^ η₁), ∑ u₂ : Fin (2 ^ η₂),
      (ProbabilityTheory.gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩).real
        {n₁ : ℝ | sicDecodeU1 alloc ch (rxSignalU1 alloc ch u₁ u₂ n₁) ≠ u₁}

/-- Operational SER of $U_3$ under actual two-stage SIC decoding (`sicDecodeU3`). -/
def serU3SicOperational {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) (σ₃ : ℝ) : ℝ :=
  (1 / ((2 ^ (η₂ + η₃) : ℕ) : ℝ)) *
    ∑ u₂ : Fin (2 ^ η₂), ∑ u₃ : Fin (2 ^ η₃),
      (ProbabilityTheory.gaussianReal 0 ⟨σ₃ ^ 2, sq_nonneg σ₃⟩).real
        {n₃ : ℝ | sicDecodeU3 alloc ch (rxSignalU3 alloc ch u₂ u₃ n₃) ≠ u₃}

/-- Definitional unfolding of `serU3SicOperational`. -/
theorem serU3SicOperational_def {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) (σ₃ : ℝ) :
    serU3SicOperational alloc ch σ₃ =
      (1 / ((2 ^ (η₂ + η₃) : ℕ) : ℝ)) *
        ∑ u₂ : Fin (2 ^ η₂), ∑ u₃ : Fin (2 ^ η₃),
          (ProbabilityTheory.gaussianReal 0 ⟨σ₃ ^ 2, sq_nonneg σ₃⟩).real
            {n₃ : ℝ | sicDecodeU3 alloc ch (rxSignalU3 alloc ch u₂ u₃ n₃) ≠ u₃} :=
  rfl

/-- Helper: exact SER of a uniformly spaced $2^\eta$-ary PAM constellation with step $d > 0$
under AWGN $\mathcal{N}(0, \sigma^2)$ ($\sigma > 0$, $\eta \ge 1$). -/
private theorem pam_ser_exact {η : ℕ} (hη : 1 ≤ η) (c : UserConstellation η)
    {step hGain σ : ℝ} (hc : c.IsUniformlySpaced step) (hh : 0 < hGain) (hσ : 0 < σ) :
    (1 / ((2 ^ η : ℕ) : ℝ)) *
      ∑ u : Fin (2 ^ η),
        (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real
          {n : ℝ | nearestIndex (Nat.two_pow_pos η) (fun v ↦ hGain * c.power v)
            (hGain * c.power u + n) ≠ u} =
      pamSerAnalytical η step hGain σ := by
  set M := 2 ^ η
  have hM : 2 ≤ M := Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega))
  set d := step * hGain
  have hd_pos : 0 < d := mul_pos hc.1 hh
  set f : Fin M → ℝ := fun v ↦ hGain * c.power v
  have hf_prog : ∀ v : Fin M, f v = f ⟨0, by omega⟩ + (v.1 : ℝ) * d := by
    intro v
    dsimp only [f, d]
    rw [c.power_eq_of_isUniformlySpaced hc v]
    ring
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := by
    simp [ne_of_gt (sq_pos_of_pos hσ)]
  set μ := ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
  have h0 : μ.real {n : ℝ | nearestIndex (Nat.two_pow_pos η) f (f ⟨0, by omega⟩ + n) ≠
      ⟨0, by omega⟩} = InformationTheory.qFunc (d / (2 * σ)) := by
    have hsub : {n : ℝ | nearestIndex (Nat.two_pow_pos η) f (f ⟨0, by omega⟩ + n) ≠
        ⟨0, by omega⟩} = Set.Ioi (d / 2) ∪
        ({n : ℝ | nearestIndex (Nat.two_pow_pos η) f (f ⟨0, by omega⟩ + n) ≠
          ⟨0, by omega⟩ ∧ n ∉ Set.Ioi (d / 2)} : Set ℝ) := by
      ext n
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ioi]
      constructor
      · intro hne
        by_cases hgt : d / 2 < n
        · exact Or.inl hgt
        · exact Or.inr ⟨hne, hgt⟩
      · rintro (hgt | ⟨hne, _⟩)
        · exact (pam_nearestIndex_zero_iff hM hd_pos hf_prog _).2 (by linarith)
        · exact hne
    have hfin : ({n : ℝ | nearestIndex (Nat.two_pow_pos η) f (f ⟨0, by omega⟩ + n) ≠
        ⟨0, by omega⟩ ∧ n ∉ Set.Ioi (d / 2)} : Set ℝ).Finite := by
      refine (Set.finite_singleton (d / 2)).subset fun n hn ↦ ?_
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi, not_lt, Set.mem_singleton_iff] at hn ⊢
      by_contra hne
      exact hn.1 ((pam_nearestIndex_zero_iff hM hd_pos hf_prog _).1
        (by linarith [lt_of_le_of_ne hn.2 hne]))
    rw [gaussianReal_real_eq_of_union_finite hv hsub hfin,
      gaussianReal_real_Ioi_eq_qFunc hσ, div_div]
  have hlast : μ.real {n : ℝ | nearestIndex (Nat.two_pow_pos η) f
      (f ⟨M - 1, by omega⟩ + n) ≠ ⟨M - 1, by omega⟩} =
      InformationTheory.qFunc (d / (2 * σ)) := by
    have hsub : {n : ℝ | nearestIndex (Nat.two_pow_pos η) f
        (f ⟨M - 1, by omega⟩ + n) ≠ ⟨M - 1, by omega⟩} = Set.Iio (-(d / 2)) ∪
        ({n : ℝ | nearestIndex (Nat.two_pow_pos η) f
          (f ⟨M - 1, by omega⟩ + n) ≠ ⟨M - 1, by omega⟩ ∧ n ∉ Set.Iio (-(d / 2))} : Set ℝ) := by
      ext n
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Iio]
      constructor
      · intro hne
        by_cases hlt : n < -(d / 2)
        · exact Or.inl hlt
        · exact Or.inr ⟨hne, hlt⟩
      · rintro (hlt | ⟨hne, _⟩)
        · exact (pam_nearestIndex_last_iff hM hd_pos hf_prog _).2 (by linarith)
        · exact hne
    have hfin : ({n : ℝ | nearestIndex (Nat.two_pow_pos η) f
        (f ⟨M - 1, by omega⟩ + n) ≠ ⟨M - 1, by omega⟩ ∧
        n ∉ Set.Iio (-(d / 2))} : Set ℝ).Finite := by
      refine (Set.finite_singleton (-(d / 2))).subset fun n hn ↦ ?_
      simp only [Set.mem_ofPred_eq, Set.mem_Iio, not_lt, Set.mem_singleton_iff] at hn ⊢
      by_contra hne
      exact hn.1 ((pam_nearestIndex_last_iff hM hd_pos hf_prog _).1
        (by linarith [lt_of_le_of_ne hn.2 (Ne.symm hne)]))
    rw [gaussianReal_real_eq_of_union_finite hv hsub hfin,
      gaussianReal_real_Iio_neg_eq_qFunc hσ, div_div]
  have hint (u : Fin M) (hu0 : 0 < u.1) (hum : u.1 + 1 < M) :
      μ.real {n : ℝ | nearestIndex (Nat.two_pow_pos η) f (f u + n) ≠ u} =
        2 * InformationTheory.qFunc (d / (2 * σ)) := by
    have hsub : {n : ℝ | nearestIndex (Nat.two_pow_pos η) f (f u + n) ≠ u} =
        {n : ℝ | n < -(d / 2) ∨ d / 2 < n} ∪
        ({n : ℝ | nearestIndex (Nat.two_pow_pos η) f (f u + n) ≠ u ∧
          n ∉ {n : ℝ | n < -(d / 2) ∨ d / 2 < n}} : Set ℝ) := by
      ext n
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · intro hne
        by_cases hor : n < -(d / 2) ∨ d / 2 < n
        · exact Or.inl hor
        · exact Or.inr ⟨hne, hor⟩
      · rintro (hor | ⟨hne, _⟩)
        · exact (pam_nearestIndex_interior_iff hM hd_pos hf_prog u hu0 hum _).2
            (by rcases hor with h1 | h2 <;> [left; right] <;> linarith)
        · exact hne
    have hfin : ({n : ℝ | nearestIndex (Nat.two_pow_pos η) f (f u + n) ≠ u ∧
        n ∉ {n : ℝ | n < -(d / 2) ∨ d / 2 < n}} : Set ℝ).Finite := by
      refine (({-(d / 2), d / 2} : Set ℝ).toFinite).subset fun n hn ↦ ?_
      simp only [Set.mem_ofPred_eq, not_or, not_lt, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hn ⊢
      by_contra hne
      push Not at hne
      have hlo : -(d / 2) < n := lt_of_le_of_ne hn.2.1 (Ne.symm hne.1)
      have hhi : n < d / 2 := lt_of_le_of_ne hn.2.2 hne.2
      exact hn.1 ((pam_nearestIndex_interior_iff hM hd_pos hf_prog u hu0 hum _).1
        ⟨by linarith, by linarith⟩)
    rw [gaussianReal_real_eq_of_union_finite hv hsub hfin,
      gaussianReal_real_union_tails_eq_qFunc hσ (by linarith), div_div]
    ring
  have hsplit := Fin.sum_univ_eq_sum_range
    (fun k ↦ if hk : k < M then
      μ.real {n : ℝ | nearestIndex (Nat.two_pow_pos η) f (f ⟨k, hk⟩ + n) ≠ ⟨k, hk⟩}
    else 0) M
  have hsum_fin : (∑ u : Fin M,
      μ.real {n : ℝ | nearestIndex (Nat.two_pow_pos η) f (f u + n) ≠ u}) =
      ∑ k ∈ Finset.range M,
        if hk : k < M then
          μ.real {n : ℝ | nearestIndex (Nat.two_pow_pos η) f (f ⟨k, hk⟩ + n) ≠ ⟨k, hk⟩}
        else 0 := by
    rw [← hsplit]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [u.2]
  rw [hsum_fin]
  conv_lhs =>
    arg 2
    arg 1
    rw [show M = (M - 1) + 1 by omega]
  rw [Finset.sum_range_succ]
  conv_lhs =>
    arg 2
    arg 1
    arg 1
    rw [show M - 1 = (M - 2) + 1 by omega]
  rw [Finset.sum_range_succ', dite_eq_left (by omega), dite_eq_left (by omega), hlast, h0]
  have hconst : ∑ _x ∈ Finset.range (M - 2),
      (2 * InformationTheory.qFunc (d / (2 * σ))) =
      (((M - 2 : ℕ) : ℝ)) * (2 * InformationTheory.qFunc (d / (2 * σ))) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmid : (∑ x ∈ Finset.range (M - 2),
      if hk : x + 1 < M then
        μ.real {n : ℝ | nearestIndex (Nat.two_pow_pos η) f (f ⟨x + 1, hk⟩ + n) ≠ ⟨x + 1, hk⟩}
      else 0) =
      (((M - 2 : ℕ) : ℝ)) * (2 * InformationTheory.qFunc (d / (2 * σ))) := by
    rw [← hconst]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxlt : x < M - 2 := Finset.mem_range.mp hx
    have hk : x + 1 < M := by omega
    rw [dite_eq_left hk]
    exact hint ⟨x + 1, hk⟩ (by dsimp only; omega) (by dsimp only; omega)
  rw [hmid]
  unfold pamSerAnalytical
  have hM_ne : ((2 ^ η : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos η).ne'
  have hcast : (((M - 2 : ℕ) : ℝ)) = ((2 ^ η : ℕ) : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  rw [hcast]
  field_simp [hM_ne]
  ring

/-- **Remark 1 (exact zero-error-propagation formula for $U_1$)**:
assuming zero error propagation through SIC of $U_2$, the SER of $U_1$ equals
$2(1 - 2^{-\eta_1})
Q\left(\frac{|\widetilde{P_{1,1}^2} - \widetilde{P_{1,1}^1}| h_{11}}{2\sigma_1}\right)$. -/
theorem remark1_ser_u1_no_error_prop {η₁ η₂ η₃ : ℕ} {alloc : MultiCellNomaAllocation η₁ η₂ η₃}
    {ch : TwoCellVlcChannel} {lam1 lam12 lam22 lam3 σ₁ : ℝ}
    (hord : IsOrderedAllocation alloc lam1 lam12 lam22 lam3)
    (hh11 : 0 < ch.h11) (hη₁ : 1 ≤ η₁) (hσ₁ : 0 < σ₁) :
    have h1 : 1 < 2 ^ η₁ := Nat.one_lt_two_pow (by omega)
    serU1NoErrorPropOperational alloc ch σ₁ =
      pamSerAnalytical η₁
        |alloc.p11.power ⟨1, h1⟩ - alloc.p11.power ⟨0, Nat.two_pow_pos η₁⟩| ch.h11 σ₁ := by
  dsimp only
  have h1 : 1 < 2 ^ η₁ := Nat.one_lt_two_pow (by omega)
  have habs : |alloc.p11.power ⟨1, h1⟩ - alloc.p11.power ⟨0, Nat.two_pow_pos η₁⟩| = lam1 := by
    rw [abs_sub_comm]
    exact alloc.p11.abs_sub_succ_of_isUniformlySpaced hord.1 0 h1
  rw [habs]
  exact pam_ser_exact hη₁ alloc.p11 hord.1 hh11 hσ₁

/-- **Remark 1 (exact zero-error-propagation formula for $U_3$)**:
assuming zero error propagation through SIC of $U_2$, the SER of $U_3$ equals
$2(1 - 2^{-\eta_3})
Q\left(\frac{|\widetilde{P_{2,3}^2} - \widetilde{P_{2,3}^1}| h_{32}}{2\sigma_3}\right)$. -/
theorem remark1_ser_u3_no_error_prop {η₁ η₂ η₃ : ℕ} {alloc : MultiCellNomaAllocation η₁ η₂ η₃}
    {ch : TwoCellVlcChannel} {lam1 lam12 lam22 lam3 σ₃ : ℝ}
    (hord : IsOrderedAllocation alloc lam1 lam12 lam22 lam3)
    (hh32 : 0 < ch.h32) (hη₃ : 1 ≤ η₃) (hσ₃ : 0 < σ₃) :
    have h1 : 1 < 2 ^ η₃ := Nat.one_lt_two_pow (by omega)
    serU3NoErrorPropOperational alloc ch σ₃ =
      pamSerAnalytical η₃
        |alloc.p23.power ⟨1, h1⟩ - alloc.p23.power ⟨0, Nat.two_pow_pos η₃⟩| ch.h32 σ₃ := by
  dsimp only
  have h1 : 1 < 2 ^ η₃ := Nat.one_lt_two_pow (by omega)
  have habs : |alloc.p23.power ⟨1, h1⟩ - alloc.p23.power ⟨0, Nat.two_pow_pos η₃⟩| = lam3 := by
    rw [abs_sub_comm]
    exact alloc.p23.abs_sub_succ_of_isUniformlySpaced hord.2.2.2 0 h1
  rw [habs]
  exact pam_ser_exact hη₃ alloc.p23 hord.2.2.2 hh32 hσ₃

end Papers.arxiv_2106_06187

end
