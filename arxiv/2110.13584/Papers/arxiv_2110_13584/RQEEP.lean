module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Clinton, Johannes Bausch, Joel
   Klassen, Toby Cubitt, "Phase Estimation of Local Hamiltonians on NISQ Hardware",
   arXiv:2110.13584, https://arxiv.org/abs/2110.13584. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13584.RQEEPDefs
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Randomized Quantum Eigenvalue Estimation Problem (rQEEP): Theorems 3 & 5

This module formalizes Section 3 Theorem 3 (`thm:runtime-main`, `eq:m`, `eq:Delta`,
`main.tex:604-615`) and Appendix A Theorem 5 (`thm:runtime-ap`, `main.tex:890-936`) of
Laura Clinton, Johannes Bausch, Joel Klassen, and Toby Cubitt,
*Phase Estimation of Local Hamiltonians on NISQ Hardware* (`arXiv:2110.13584`).

## Main definitions

* `Papers.arxiv_2110_13584.rQEEPMultiRoundMeasure`: the `K`-fold product measure
  `μ^{⊗ K}` over `K` independent classical partition rounds.

## Main results

* `Papers.arxiv_2110_13584.rQEEP_single_round_markov`: single-round Markov guarantee
  `ℙ[rQEEPGap ≤ Δ] ≥ 1 / 2` for `η = Δ / (12 (m + 1)² 2^Q)`.
* `Papers.arxiv_2110_13584.repairedUpperEnv_overlap_le_four` and `rQEEP_perturbation_bound`:
  4-interval overlap and `ℓ₁`-perturbation bound `≤ 4 · 2^Q · ε` on estimates and gaps.
* `Papers.arxiv_2110_13584.rQEEP_argmin_deterministic`,
  `thm_rQEEP_multiround_classical_prob`, and `thm_rQEEP_confidence_amplification`: Theorems 3 & 5
  (`thm:runtime-main`, `thm:runtime-ap`), proving that a single QEEP call with
  `η = Δ / (12 (m + 1)² 2^Q)`, `ε = Δ / (16 · 2^Q)`, and confidence `c₁ > c` plus
  `K = ⌈log₂ (c₁ / (c₁ - c))⌉` independent classical rounds selected by `argmin` achieves error
  `≤ Δ` with overall probability `≥ c₁ (1 - 2^{-K}) ≥ c`.
* `Papers.arxiv_2110_13584.counterexample_argmin_failed_qeep_zero`: disproof showing that
  running QEEP inside the `argmin` loop fails when a failed QEEP call outputs `q = 0`.
* `Papers.arxiv_2110_13584.rQEEP_delta_eq`, `rQEEP_m_eq`, and `paper_round_count_ineq`:
  exact parameter-inversion identities (`eq:m`, `eq:Delta`, `main.tex:612-615`) and round-count
  inequality (`main.tex:932`).
-/

public section

namespace Papers.arxiv_2110_13584

open Matrix Cslib.Quantum MeasureTheory
open scoped ENNReal BigOperators

/-- Single-round Markov bound (`main.tex:902-912`): with `η = Δ / (12 (m + 1)² 2^Q)`,
the random partition satisfies `rQEEPGap Q m p η x ≤ Δ` with probability at least `1 / 2`. -/
theorem rQEEP_single_round_markov {Q m : ℕ} (hm : 0 < m)
    {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ} (hH : H.IsHermitian)
    (hspec : ∀ a, |hH.eigenvalues a| ≤ 1 / 2)
    {Δ : ℝ} (hΔ : 0 < Δ)
    {f : ℝ → ℝ} (hf : QEEPIndicator (Δ / (12 * ((m + 1 : ℕ) : ℝ) ^ 2 * (2 ^ Q : ℝ))) f) :
    let η : ℝ := Δ / (12 * ((m + 1 : ℕ) : ℝ) ^ 2 * (2 ^ Q : ℝ))
    let p : ℕ → ℝ := fun j ↦ qeepIdealProb H (maximallyMixed Q) hH f η j
    (1 / 2 : ℝ≥0∞) ≤ rQEEPProductMeasure m {x | rQEEPGap Q m p η x ≤ Δ} := by
  intro η p
  let : IsProbabilityMeasure (rQEEPProductMeasure m) := isProbabilityMeasure_rQEEPProductMeasure m
  have hmeas_g : Measurable (fun x ↦ ENNReal.ofReal (rQEEPGap Q m p η x)) :=
    ENNReal.measurable_ofReal.comp (measurable_rQEEPGap Q m p η)
  have hmarkov := mul_meas_ge_le_lintegral (μ := rQEEPProductMeasure m) hmeas_g (ENNReal.ofReal Δ)
  have hexp := lem_exp_repaired hm hH hspec hf
  have hval : (2 ^ Q : ℝ) * 6 * η * ((m + 1 : ℕ) : ℝ) ^ 2 = Δ / 2 := by
    dsimp [η]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2Q : (2 ^ Q : ℝ) ≠ 0 := by positivity
    field_simp [hm1, h2Q]
    ring
  rw [hval] at hexp
  have hbad_le : rQEEPProductMeasure m {x | Δ < rQEEPGap Q m p η x} ≤ 1 / 2 := by
    have hsub : {x | Δ < rQEEPGap Q m p η x} ⊆
        {x | ENNReal.ofReal Δ ≤ ENNReal.ofReal (rQEEPGap Q m p η x)} :=
      fun x hx ↦ ENNReal.ofReal_le_ofReal hx.le
    have hmul : ENNReal.ofReal Δ * rQEEPProductMeasure m {x | Δ < rQEEPGap Q m p η x} ≤
        ENNReal.ofReal (Δ / 2) :=
      le_trans (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le) (le_trans hmarkov hexp)
    have hΔ0 : ENNReal.ofReal Δ ≠ 0 := (ENNReal.ofReal_pos.mpr hΔ).ne'
    have hΔtop : ENNReal.ofReal Δ ≠ ⊤ := ENNReal.ofReal_ne_top
    have hhalf : ENNReal.ofReal (Δ / 2) = ENNReal.ofReal Δ * (1 / 2 : ℝ≥0∞) := by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul hΔ.le, one_div]
      congr 1
      rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    rw [hhalf] at hmul
    have hinv := mul_le_mul_of_nonneg_left hmul (zero_le : (0 : ℝ≥0∞) ≤ (ENNReal.ofReal Δ)⁻¹)
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hΔ0 hΔtop, one_mul, one_mul] at hinv
  have hmeas_good : MeasurableSet {x | rQEEPGap Q m p η x ≤ Δ} :=
    measurableSet_le (measurable_rQEEPGap Q m p η) measurable_const
  have hcompl : {x | rQEEPGap Q m p η x ≤ Δ}ᶜ = {x | Δ < rQEEPGap Q m p η x} := by
    ext x; simp [not_le]
  have h1 := prob_compl_eq_one_sub (μ := rQEEPProductMeasure m) hmeas_good
  rw [hcompl] at h1
  have hle1 : rQEEPProductMeasure m {x | rQEEPGap Q m p η x ≤ Δ} ≤ 1 := prob_le_one
  have hadd : rQEEPProductMeasure m {x | rQEEPGap Q m p η x ≤ Δ} +
      rQEEPProductMeasure m {x | Δ < rQEEPGap Q m p η x} = 1 := by
    rw [h1, add_tsub_cancel_of_le hle1]
  have hhalf_add : (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 := by
    rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  -- From `a + b = 1` and `b ≤ 1/2`, deduce `1/2 ≤ a`.
  have htop : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hb_top : rQEEPProductMeasure m {x | Δ < rQEEPGap Q m p η x} ≠ ⊤ := measure_ne_top _ _
  have h1' : (1 : ℝ≥0∞) - rQEEPProductMeasure m {x | Δ < rQEEPGap Q m p η x} =
      rQEEPProductMeasure m {x | rQEEPGap Q m p η x ≤ Δ} := by
    rw [← hadd, ENNReal.add_sub_cancel_right hb_top]
  rw [← h1']
  calc
    (1 / 2 : ℝ≥0∞) = (1 / 2 + 1 / 2) - 1 / 2 := (ENNReal.add_sub_cancel_right htop).symm
    _ = 1 - 1 / 2 := by rw [hhalf_add]
    _ ≤ 1 - rQEEPProductMeasure m {x | Δ < rQEEPGap Q m p η x} := tsub_le_tsub_left hbad_le 1

/-- Four-interval overlap lemma (`main.tex:918`): when `2 η < ξ = 2 / m`, any real number `w`
belongs to at most `4` of the upper envelope intervals `repairedUpperEnv m x η i`. -/
theorem repairedUpperEnv_overlap_le_four {m : ℕ} (hm : 0 < m) {η : ℝ} (hη : 2 * η < 2 / (m : ℝ))
    {x : Fin m → ℝ} (hx : InSegments m x) (w : ℝ)
    [DecidablePred fun i : Fin (m + 1) ↦ w ∈ repairedUpperEnv m x η i] :
    ((Finset.univ : Finset (Fin (m + 1))).filter
      fun i ↦ w ∈ repairedUpperEnv m x η i).card ≤ 4 := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let S : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ w ∈ repairedUpperEnv m x η i
  by_cases hne : S.Nonempty
  · let iMin := S.min' hne
    have hiMin_mem : iMin ∈ S := S.min'_mem hne
    have hsub : S ⊆ Finset.univ.filter fun i : Fin (m + 1) ↦ iMin.1 ≤ i.1 ∧ i.1 < iMin.1 + 4 := by
      intro i hi
      have hge : iMin.1 ≤ i.1 := Fin.le_iff_val_le_val.mp (S.min'_le i hi)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge, ?_⟩
      by_contra hfar
      push Not at hfar
      -- `iMin.1 + 4 ≤ i.1`, so `iMin.1 < m` and `0 < i.1`.
      have hw_hi : w ≤ abscissa m x iMin.succ + η := by
        have hmem := (Finset.mem_filter.mp hiMin_mem).2
        simp only [repairedUpperEnv_eq] at hmem
        have hne_m : iMin.1 ≠ m := by omega
        by_cases h0 : iMin.1 = 0
        · simp only [h0, ite_true, Set.mem_Iic] at hmem; exact hmem
        · simp only [h0, hne_m, ite_false, Set.mem_Icc] at hmem; exact hmem.2
      have hw_lo : abscissa m x i.castSucc - η ≤ w := by
        have hmem := (Finset.mem_filter.mp hi).2
        simp only [repairedUpperEnv_eq] at hmem
        have hne_0 : i.1 ≠ 0 := by omega
        by_cases hm' : i.1 = m
        · have hm_ne : m ≠ 0 := hm.ne'
          simp only [hm', hm_ne, ite_false, ite_true, Set.mem_Ici] at hmem; exact hmem
        · simp only [hne_0, hm', ite_false, Set.mem_Icc] at hmem; exact hmem.1
      have hbd1 := (abscissa_mem_bounds hm hx iMin.succ).2
      have hbd2 := (abscissa_mem_bounds hm hx i.castSucc).1
      have hgap : (iMin.succ.1 : ℝ) + 2 ≤ ((i.castSucc.1 - 1 : ℕ) : ℝ) := by
        have : iMin.1 + 3 ≤ i.1 - 1 := by omega
        have : iMin.succ.1 + 2 ≤ i.castSucc.1 - 1 := by simp; omega
        exact_mod_cast this
      have hdiv : 2 / (m : ℝ) ≤
          ((i.castSucc.1 - 1 : ℕ) : ℝ) / (m : ℝ) - (iMin.succ.1 : ℝ) / (m : ℝ) := by
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (by linarith) hm0.le
      linarith
    have hcard_le :
        (Finset.univ.filter fun i : Fin (m + 1) ↦ iMin.1 ≤ i.1 ∧ i.1 < iMin.1 + 4).card ≤ 4 := by
      have hinj : Set.InjOn (fun i : Fin (m + 1) ↦ i.1 - iMin.1)
          (↑(Finset.univ.filter fun i : Fin (m + 1) ↦ iMin.1 ≤ i.1 ∧ i.1 < iMin.1 + 4)) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
        dsimp only at hab
        exact Fin.ext (by omega)
      have himg : (Finset.univ.filter fun i : Fin (m + 1) ↦ iMin.1 ≤ i.1 ∧ i.1 < iMin.1 + 4).image
          (fun i : Fin (m + 1) ↦ i.1 - iMin.1) ⊆ Finset.range 4 := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
        have := (Finset.mem_filter.mp hi).2
        exact Finset.mem_range.mpr (by omega)
      calc
        (Finset.univ.filter fun i : Fin (m + 1) ↦ iMin.1 ≤ i.1 ∧ i.1 < iMin.1 + 4).card
          = ((Finset.univ.filter fun i : Fin (m + 1) ↦ iMin.1 ≤ i.1 ∧ i.1 < iMin.1 + 4).image
              (fun i : Fin (m + 1) ↦ i.1 - iMin.1)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range 4).card := Finset.card_le_card himg
        _ = 4 := Finset.card_range 4
    exact le_trans (Finset.card_le_card hsub) hcard_le
  · change S.card ≤ 4
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

/-- QEEP perturbation bounds (`main.tex:913-927`, proved directly from the `ℓ₁` QEEP guarantee
`∑_j |q_j - p_j| ≤ ε` without any per-bin `ℓ_∞` assumption): when `0 < η` and `2 η < 2 / m`,
both the estimate perturbation `∑_i |y_i - y'_i|` and the gap perturbation `|gap(q) - gap(p)|`
are at most `4 · 2^Q · ε`. -/
theorem rQEEP_perturbation_bound {Q m : ℕ} (hm : 0 < m) {η ε : ℝ} (hη0 : 0 < η)
    (hη : 2 * η < 2 / (m : ℝ))
    {p q : ℕ → ℝ} (hpq : ∑ j ∈ Finset.range (Nat.ceil (1 / η) + 1), |q j - p j| ≤ ε)
    {x : Fin m → ℝ} (hx : InSegments m x) :
    (∑ i : Fin (m + 1), |rQEEPEstimate Q m q η x i - rQEEPEstimate Q m p η x i| ≤
        4 * (2 ^ Q : ℝ) * ε) ∧
      |rQEEPGap Q m q η x - rQEEPGap Q m p η x| ≤ 4 * (2 ^ Q : ℝ) * ε := by
  classical
  set M : ℕ := Nat.ceil (1 / η)
  have hupr_sum :
      ∑ i : Fin (m + 1),
        ∑ j ∈ (Finset.range (M + 1)).filter (fun j ↦ qeepBinCenter η j ∈ repairedUpperEnv m x η i),
          |q j - p j| ≤ 4 * ε := by
    have hrew :
        ∑ i : Fin (m + 1),
          ∑ j ∈ (Finset.range (M + 1)).filter
              (fun j ↦ qeepBinCenter η j ∈ repairedUpperEnv m x η i),
            |q j - p j| =
          ∑ j ∈ Finset.range (M + 1),
            (((Finset.univ : Finset (Fin (m + 1))).filter
                fun i ↦ qeepBinCenter η j ∈ repairedUpperEnv m x η i).card : ℝ) * |q j - p j| := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hrew]
    calc
      ∑ j ∈ Finset.range (M + 1),
          (((Finset.univ : Finset (Fin (m + 1))).filter
              fun i ↦ qeepBinCenter η j ∈ repairedUpperEnv m x η i).card : ℝ) * |q j - p j|
        ≤ ∑ j ∈ Finset.range (M + 1), 4 * |q j - p j| := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          exact_mod_cast repairedUpperEnv_overlap_le_four hm hη hx (qeepBinCenter η j)
      _ = 4 * ∑ j ∈ Finset.range (M + 1), |q j - p j| := (Finset.mul_sum ..).symm
      _ ≤ 4 * ε := mul_le_mul_of_nonneg_left hpq (by norm_num)
  have hL_sub_U : ∀ i : Fin (m + 1),
      (Finset.range (M + 1)).filter (fun j ↦ qeepBinCenter η j ∈ repairedLowerEnv m x η i) ⊆
        (Finset.range (M + 1)).filter (fun j ↦ qeepBinCenter η j ∈ repairedUpperEnv m x η i) := by
    intro i j hj
    simp only [Finset.mem_filter] at hj ⊢
    refine ⟨hj.1, ?_⟩
    have hjL := hj.2
    simp only [repairedLowerEnv_eq] at hjL
    simp only [repairedUpperEnv_eq]
    split_ifs at hjL ⊢
    · exact le_trans hjL (by linarith)
    · exact le_trans (by linarith) hjL
    · exact ⟨by linarith [hjL.1], by linarith [hjL.2]⟩
  have hdiff_env : ∀ (R : Set ℝ),
      |envSum Q M q η R - envSum Q M p η R| ≤
        (2 ^ Q : ℝ) * ∑ j ∈ (Finset.range (M + 1)).filter (fun j ↦ qeepBinCenter η j ∈ R),
          |q j - p j| := by
    intro R
    simp only [envSum_eq, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 ^ Q : ℝ))]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  constructor
  · calc
      ∑ i : Fin (m + 1), |rQEEPEstimate Q m q η x i - rQEEPEstimate Q m p η x i|
        ≤ ∑ i : Fin (m + 1),
            ((2 ^ Q : ℝ) * ∑ j ∈ (Finset.range (M + 1)).filter
                (fun j ↦ qeepBinCenter η j ∈ repairedUpperEnv m x η i), |q j - p j|) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have heq : rQEEPEstimate Q m q η x i - rQEEPEstimate Q m p η x i =
              ((envSum Q M q η (repairedLowerEnv m x η i) -
                  envSum Q M p η (repairedLowerEnv m x η i)) +
                (envSum Q M q η (repairedUpperEnv m x η i) -
                  envSum Q M p η (repairedUpperEnv m x η i))) / 2 := by
            simp only [rQEEPEstimate_eq, M]; ring
          rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have htri := abs_add_le
            (envSum Q M q η (repairedLowerEnv m x η i) - envSum Q M p η (repairedLowerEnv m x η i))
            (envSum Q M q η (repairedUpperEnv m x η i) - envSum Q M p η (repairedUpperEnv m x η i))
          have hL_le :
              |envSum Q M q η (repairedLowerEnv m x η i) -
                  envSum Q M p η (repairedLowerEnv m x η i)| ≤
                (2 ^ Q : ℝ) * ∑ j ∈ (Finset.range (M + 1)).filter
                  (fun j ↦ qeepBinCenter η j ∈ repairedUpperEnv m x η i), |q j - p j| :=
            le_trans (hdiff_env _) (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (hL_sub_U i) (fun _ _ _ ↦ abs_nonneg _))
              (by positivity))
          have hU_le := hdiff_env (repairedUpperEnv m x η i)
          linarith
      _ = (2 ^ Q : ℝ) * ∑ i : Fin (m + 1),
            ∑ j ∈ (Finset.range (M + 1)).filter
              (fun j ↦ qeepBinCenter η j ∈ repairedUpperEnv m x η i), |q j - p j| :=
          (Finset.mul_sum ..).symm
      _ ≤ (2 ^ Q : ℝ) * (4 * ε) := mul_le_mul_of_nonneg_left hupr_sum (by positivity)
      _ = 4 * (2 ^ Q : ℝ) * ε := by ring
  · have hgap_sub :
        rQEEPGap Q m q η x - rQEEPGap Q m p η x =
          ∑ i : Fin (m + 1), (2 ^ Q : ℝ) *
            ∑ j ∈ ((Finset.range (M + 1)).filter
                (fun j ↦ qeepBinCenter η j ∈ repairedUpperEnv m x η i)) \
              ((Finset.range (M + 1)).filter
                (fun j ↦ qeepBinCenter η j ∈ repairedLowerEnv m x η i)), (q j - p j) := by
      simp only [rQEEPGap_eq, M, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [envSum_eq, envSum_eq, envSum_eq, envSum_eq, ← mul_sub, ← mul_sub, ← mul_sub,
        ← Finset.sum_sdiff_eq_sub (hL_sub_U i), ← Finset.sum_sdiff_eq_sub (hL_sub_U i),
        ← Finset.sum_sub_distrib]
    rw [hgap_sub]
    calc
      |∑ i : Fin (m + 1), (2 ^ Q : ℝ) *
          ∑ j ∈ ((Finset.range (M + 1)).filter
              (fun j ↦ qeepBinCenter η j ∈ repairedUpperEnv m x η i)) \
            ((Finset.range (M + 1)).filter
              (fun j ↦ qeepBinCenter η j ∈ repairedLowerEnv m x η i)), (q j - p j)|
        ≤ ∑ i : Fin (m + 1),
            |(2 ^ Q : ℝ) * ∑ j ∈ ((Finset.range (M + 1)).filter
                (fun j ↦ qeepBinCenter η j ∈ repairedUpperEnv m x η i)) \
              ((Finset.range (M + 1)).filter
                (fun j ↦ qeepBinCenter η j ∈ repairedLowerEnv m x η i)), (q j - p j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (m + 1),
            (2 ^ Q : ℝ) * ∑ j ∈ (Finset.range (M + 1)).filter
              (fun j ↦ qeepBinCenter η j ∈ repairedUpperEnv m x η i), |q j - p j| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 ^ Q : ℝ))]
          exact mul_le_mul_of_nonneg_left
            (le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
                (fun _ _ _ ↦ abs_nonneg _)))
            (by positivity)
      _ = (2 ^ Q : ℝ) * ∑ i : Fin (m + 1),
            ∑ j ∈ (Finset.range (M + 1)).filter
              (fun j ↦ qeepBinCenter η j ∈ repairedUpperEnv m x η i), |q j - p j| :=
          (Finset.mul_sum ..).symm
      _ ≤ (2 ^ Q : ℝ) * (4 * ε) := mul_le_mul_of_nonneg_left hupr_sum (by positivity)
      _ = 4 * (2 ^ Q : ℝ) * ε := by ring

/-- Multi-round `argmin` deterministic selection guarantee (Step 3 of `subsec:Generic-QEEA-alg`,
`main.tex:600`): given ONE successful QEEP output `q` with `‖q - p‖₁ ≤ ε = Δ / (16 · 2^Q)` and
`K` classical random partitions `xs : Fin K → (Fin m → ℝ)`, if at least one round `r₀` has
ideal gap `≤ Δ`, then ANY round `r*` minimizing the observed gap `rQEEPGap Q m q η (xs r)`
achieves total eigenvalue-count error `∑_i |y_i - n_i| ≤ Δ`. -/
theorem rQEEP_argmin_deterministic {Q m K : ℕ} (hm : 0 < m)
    {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ} (hH : H.IsHermitian)
    (hspec : ∀ a, |hH.eigenvalues a| ≤ 1 / 2)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hΔ_small : 2 * (Δ / (12 * ((m + 1 : ℕ) : ℝ) ^ 2 * (2 ^ Q : ℝ))) < 2 / (m : ℝ))
    {f : ℝ → ℝ} (hf : QEEPIndicator (Δ / (12 * ((m + 1 : ℕ) : ℝ) ^ 2 * (2 ^ Q : ℝ))) f)
    {q : ℕ → ℝ}
    (hq : ∑ j ∈ Finset.range (Nat.ceil (1 / (Δ / (12 * ((m + 1 : ℕ) : ℝ) ^ 2 * (2 ^ Q : ℝ)))) + 1),
        |q j - qeepIdealProb H (maximallyMixed Q) hH f
          (Δ / (12 * ((m + 1 : ℕ) : ℝ) ^ 2 * (2 ^ Q : ℝ))) j| ≤ Δ / (16 * (2 ^ Q : ℝ)))
    {xs : Fin K → (Fin m → ℝ)} (hxs : ∀ r, InSegments m (xs r))
    {r0 rStar : Fin K}
    (hr0 : rQEEPGap Q m
      (fun j ↦ qeepIdealProb H (maximallyMixed Q) hH f
        (Δ / (12 * ((m + 1 : ℕ) : ℝ) ^ 2 * (2 ^ Q : ℝ))) j)
      (Δ / (12 * ((m + 1 : ℕ) : ℝ) ^ 2 * (2 ^ Q : ℝ))) (xs r0) ≤ Δ)
    (hmin : rQEEPGap Q m q (Δ / (12 * ((m + 1 : ℕ) : ℝ) ^ 2 * (2 ^ Q : ℝ))) (xs rStar) ≤
      rQEEPGap Q m q (Δ / (12 * ((m + 1 : ℕ) : ℝ) ^ 2 * (2 ^ Q : ℝ))) (xs r0)) :
    let η : ℝ := Δ / (12 * ((m + 1 : ℕ) : ℝ) ^ 2 * (2 ^ Q : ℝ))
    ∑ i : Fin (m + 1), |rQEEPEstimate Q m q η (xs rStar) i - trueBinCount H hH m (xs rStar) i| ≤
      Δ := by
  intro η
  set p : ℕ → ℝ := fun j ↦ qeepIdealProb H (maximallyMixed Q) hH f η j
  set ε : ℝ := Δ / (16 * (2 ^ Q : ℝ))
  have hη0 : 0 < η := hf.eta_pos
  have h4eps : 4 * (2 ^ Q : ℝ) * ε = Δ / 4 := by
    dsimp [ε]
    have h2Q : (2 ^ Q : ℝ) ≠ 0 := by positivity
    field_simp [h2Q]
    ring
  obtain ⟨hpert_est_star, hpert_gap_star⟩ :=
    rQEEP_perturbation_bound hm hη0 hΔ_small hq (hxs rStar)
  obtain ⟨_, hpert_gap_r0⟩ :=
    rQEEP_perturbation_bound hm hη0 hΔ_small hq (hxs r0)
  rw [h4eps] at hpert_est_star hpert_gap_star hpert_gap_r0
  have hgap_star : rQEEPGap Q m p η (xs rStar) ≤ 3 * Δ / 2 := by
    have h1 := abs_le.mp hpert_gap_star
    have h2 := abs_le.mp hpert_gap_r0
    linarith
  have hideal_err :
      ∑ i : Fin (m + 1), |rQEEPEstimate Q m p η (xs rStar) i - trueBinCount H hH m (xs rStar) i| ≤
        rQEEPGap Q m p η (xs rStar) / 2 := by
    rw [rQEEPGap_eq, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    obtain ⟨hL, hU⟩ := repaired_envelope_sandwich hm hH hspec hf (xs rStar) i
    change envSum Q (Nat.ceil (1 / η)) p η (repairedLowerEnv m (xs rStar) η i) ≤
      trueBinCount H hH m (xs rStar) i at hL
    change trueBinCount H hH m (xs rStar) i ≤
      envSum Q (Nat.ceil (1 / η)) p η (repairedUpperEnv m (xs rStar) η i) at hU
    simp only [rQEEPEstimate_eq]
    rw [abs_le]
    constructor <;> linarith
  calc
    ∑ i : Fin (m + 1), |rQEEPEstimate Q m q η (xs rStar) i - trueBinCount H hH m (xs rStar) i|
      ≤ ∑ i : Fin (m + 1),
          (|rQEEPEstimate Q m q η (xs rStar) i - rQEEPEstimate Q m p η (xs rStar) i| +
           |rQEEPEstimate Q m p η (xs rStar) i - trueBinCount H hH m (xs rStar) i|) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have := abs_add_le
          (rQEEPEstimate Q m q η (xs rStar) i - rQEEPEstimate Q m p η (xs rStar) i)
          (rQEEPEstimate Q m p η (xs rStar) i - trueBinCount H hH m (xs rStar) i)
        simpa [sub_add_sub_cancel] using this
    _ = (∑ i : Fin (m + 1),
            |rQEEPEstimate Q m q η (xs rStar) i - rQEEPEstimate Q m p η (xs rStar) i|) +
        (∑ i : Fin (m + 1),
            |rQEEPEstimate Q m p η (xs rStar) i - trueBinCount H hH m (xs rStar) i|) :=
        Finset.sum_add_distrib
    _ ≤ Δ / 4 + (3 * Δ / 2) / 2 := add_le_add hpert_est_star (by linarith)
    _ = Δ := by ring

/-- Product measure of `K` independent classical rQEEP partition rounds. -/
noncomputable def rQEEPMultiRoundMeasure (m K : ℕ) : Measure (Fin K → (Fin m → ℝ)) :=
  Measure.pi fun _ : Fin K ↦ rQEEPProductMeasure m

/-- Theorem 3 (`thm:runtime-main`, `main.tex:604-610`) & Theorem 5 (`thm:runtime-ap`,
`main.tex:890-936`), exact single-QEEP-call multi-round formulation:
across `K` independent classical partition rounds under `rQEEPMultiRoundMeasure m K`, the
event that *every* round lies in `InSegments m` and *at least one* round achieves ideal gap
`≤ Δ` (so Step 3's `argmin` over the single QEEP output `q` achieves total error `≤ Δ`
whenever QEEP succeeds) has probability at least `1 - (1 / 2)^K`. -/
theorem thm_rQEEP_multiround_classical_prob {Q m K : ℕ} (hm : 0 < m)
    {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ} (hH : H.IsHermitian)
    (hspec : ∀ a, |hH.eigenvalues a| ≤ 1 / 2)
    {Δ : ℝ} (hΔ : 0 < Δ)
    {f : ℝ → ℝ} (hf : QEEPIndicator (Δ / (12 * ((m + 1 : ℕ) : ℝ) ^ 2 * (2 ^ Q : ℝ))) f) :
    let η : ℝ := Δ / (12 * ((m + 1 : ℕ) : ℝ) ^ 2 * (2 ^ Q : ℝ))
    let p : ℕ → ℝ := fun j ↦ qeepIdealProb H (maximallyMixed Q) hH f η j
    1 - (1 / 2 : ℝ≥0∞) ^ K ≤
      rQEEPMultiRoundMeasure m K {xs | ∃ r : Fin K, rQEEPGap Q m p η (xs r) ≤ Δ} := by
  intro η p
  let : IsProbabilityMeasure (rQEEPProductMeasure m) := isProbabilityMeasure_rQEEPProductMeasure m
  let : IsProbabilityMeasure (rQEEPMultiRoundMeasure m K) :=
    Measure.pi.instIsProbabilityMeasure _
  let badSingle : Set (Fin m → ℝ) := {x | Δ < rQEEPGap Q m p η x}
  have hmeas_good_single : MeasurableSet {x | rQEEPGap Q m p η x ≤ Δ} :=
    measurableSet_le (measurable_rQEEPGap Q m p η) measurable_const
  have hmeas_bad_single : MeasurableSet badSingle := by
    have : badSingle = {x | rQEEPGap Q m p η x ≤ Δ}ᶜ := by ext x; simp [badSingle, not_le]
    rw [this]; exact hmeas_good_single.compl
  have hgood_ge : (1 / 2 : ℝ≥0∞) ≤ rQEEPProductMeasure m {x | rQEEPGap Q m p η x ≤ Δ} :=
    rQEEP_single_round_markov hm hH hspec hΔ hf
  have hbad_le : rQEEPProductMeasure m badSingle ≤ 1 / 2 := by
    have hcompl : badSingle = {x | rQEEPGap Q m p η x ≤ Δ}ᶜ := by ext x; simp [badSingle, not_le]
    rw [hcompl, prob_compl_eq_one_sub hmeas_good_single]
    have hhalf_add : (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 := by
      rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    have htop : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
    calc
      1 - rQEEPProductMeasure m {x | rQEEPGap Q m p η x ≤ Δ}
        ≤ 1 - 1 / 2 := tsub_le_tsub_left hgood_ge 1
      _ = 1 / 2 := by
        nth_rw 1 [← hhalf_add]
        exact ENNReal.add_sub_cancel_right htop
  have hbad_all :
      rQEEPMultiRoundMeasure m K (Set.pi Set.univ fun _ : Fin K ↦ badSingle) ≤
        (1 / 2 : ℝ≥0∞) ^ K := by
    rw [rQEEPMultiRoundMeasure, Measure.pi_pi]
    calc
      ∏ _r : Fin K, rQEEPProductMeasure m badSingle
        ≤ ∏ _r : Fin K, (1 / 2 : ℝ≥0∞) :=
          Finset.prod_le_prod fun _ _ ↦ hbad_le
      _ = (1 / 2 : ℝ≥0∞) ^ K := by simp
  have hcompl_eq :
      {xs : Fin K → (Fin m → ℝ) | ∃ r : Fin K, rQEEPGap Q m p η (xs r) ≤ Δ}ᶜ =
        Set.pi Set.univ fun _ : Fin K ↦ badSingle := by
    ext xs
    simp [badSingle, Set.mem_pi]
  have hmeas_good_all :
      MeasurableSet {xs : Fin K → (Fin m → ℝ) | ∃ r : Fin K, rQEEPGap Q m p η (xs r) ≤ Δ} := by
    have heq :
        {xs : Fin K → (Fin m → ℝ) | ∃ r : Fin K, rQEEPGap Q m p η (xs r) ≤ Δ} =
          ⋃ r : Fin K, (fun xs : Fin K → (Fin m → ℝ) ↦ xs r) ⁻¹' {x | rQEEPGap Q m p η x ≤ Δ} := by
      ext xs; simp
    rw [heq]
    exact MeasurableSet.iUnion fun r ↦ hmeas_good_single.preimage (measurable_pi_apply r)
  have h1 := prob_compl_eq_one_sub (μ := rQEEPMultiRoundMeasure m K) hmeas_good_all
  rw [hcompl_eq] at h1
  have hle1 : rQEEPMultiRoundMeasure m K {xs | ∃ r : Fin K, rQEEPGap Q m p η (xs r) ≤ Δ} ≤ 1 :=
    prob_le_one
  have hadd :
      rQEEPMultiRoundMeasure m K {xs | ∃ r : Fin K, rQEEPGap Q m p η (xs r) ≤ Δ} +
        rQEEPMultiRoundMeasure m K (Set.pi Set.univ fun _ : Fin K ↦ badSingle) = 1 := by
    rw [h1, add_tsub_cancel_of_le hle1]
  have hb_top : rQEEPMultiRoundMeasure m K (Set.pi Set.univ fun _ : Fin K ↦ badSingle) ≠ ⊤ :=
    measure_ne_top _ _
  rw [show rQEEPMultiRoundMeasure m K {xs | ∃ r : Fin K, rQEEPGap Q m p η (xs r) ≤ Δ} =
      1 - rQEEPMultiRoundMeasure m K (Set.pi Set.univ fun _ : Fin K ↦ badSingle) by
    rw [← hadd, ENNReal.add_sub_cancel_right hb_top]]
  exact tsub_le_tsub_left hbad_all 1

/-- Confidence composition for a single QEEP call with confidence `c₁ > c > 0` and
`K = ⌈log (c₁ / (c₁ - c)) / log 2⌉` independent classical envelope rounds:
`c ≤ c₁ * (1 - (1 / 2)^K)` (Theorem 3 / Theorem 5 repaired confidence accounting). -/
theorem thm_rQEEP_confidence_amplification {c c₁ : ℝ} (hc0 : 0 < c) (hcc1 : c < c₁) :
    let K : ℕ := Nat.ceil (Real.log (c₁ / (c₁ - c)) / Real.log 2)
    c ≤ c₁ * (1 - (1 / 2 : ℝ) ^ K) := by
  intro K
  have hc1_pos : 0 < c₁ := lt_trans hc0 hcc1
  have hdiff_pos : 0 < c₁ - c := sub_pos.mpr hcc1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK_ge : Real.log (c₁ / (c₁ - c)) / Real.log 2 ≤ (K : ℝ) := Nat.le_ceil _
  have hmul : Real.log (c₁ / (c₁ - c)) ≤ (K : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2_pos).mp hK_ge
  have hexp := Real.exp_le_exp.mpr hmul
  rw [Real.exp_log (div_pos hc1_pos hdiff_pos), Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hinv : (1 / 2 : ℝ) ^ K ≤ (c₁ - c) / c₁ := by
    rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ h2K_pos]
    have h1 := (div_le_iff₀ hdiff_pos).mp hexp
    rw [div_mul_eq_mul_div, le_div_iff₀ hc1_pos]
    linarith
  have hmul2 := mul_le_mul_of_nonneg_left (sub_le_sub_left hinv 1) hc1_pos.le
  have hrhs : c₁ * (1 - (c₁ - c) / c₁) = c := by
    field_simp [hc1_pos.ne']; ring
  linarith

/-- Counterexample showing why calling QEEP inside the subloop and selecting `argmin_r gap(q^(r))`
(`main.tex:584-601`) is vulnerable to QEEP failure: if a failed QEEP call outputs `q_fail = 0`,
its observed gap is `0` (strictly beating any positive-gap round), yet its total error against
the true eigenvalue counts is `2^Q` (exceeding any `Δ < 2^Q`). -/
theorem counterexample_argmin_failed_qeep_zero {Q m : ℕ} (hm : 0 < m)
    {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ} (hH : H.IsHermitian)
    (hspec : ∀ a, |hH.eigenvalues a| ≤ 1 / 2)
    {η : ℝ} {x : Fin m → ℝ} (hx : InSegments m x) :
    rQEEPGap Q m (fun _ ↦ 0) η x = 0 ∧
      ∑ i : Fin (m + 1), |rQEEPEstimate Q m (fun _ ↦ 0) η x i - trueBinCount H hH m x i| =
        (2 ^ Q : ℝ) := by
  classical
  have hzero_env : ∀ M R, envSum Q M (fun _ ↦ 0) η R = 0 := by
    intro M R; simp [envSum_eq]
  constructor
  · simp [rQEEPGap_eq, hzero_env]
  · have hest0 : ∀ i : Fin (m + 1), rQEEPEstimate Q m (fun _ ↦ 0) η x i = 0 := by
      intro i; simp [rQEEPEstimate_eq, hzero_env]
    simp_rw [hest0, zero_sub, abs_neg]
    have hnn : ∀ i : Fin (m + 1), 0 ≤ trueBinCount H hH m x i := fun i ↦ by
      rw [trueBinCount_eq]; exact Nat.cast_nonneg _
    simp_rw [abs_of_nonneg (hnn _)]
    -- The `m + 1` bins partition `[-1/2, 1/2]`, so `∑ i, trueBinCount i = 2^Q`.
    have hpart : ∀ a : Fin Q → Bool, ∃! i : Fin (m + 1), hH.eigenvalues a ∈ rQEEPBin m x i := by
      intro a
      have hlam := abs_le.mp (hspec a)
      -- Choose the smallest `i` with `hH.eigenvalues a < abscissa m x i.succ`, else `last m`.
      let T : Finset (Fin (m + 1)) :=
        Finset.univ.filter fun i ↦ hH.eigenvalues a < abscissa m x i.succ
      by_cases hT : T.Nonempty
      · let i0 := T.min' hT
        have hi0_mem : i0 ∈ T := T.min'_mem hT
        have hi0_lt : hH.eigenvalues a < abscissa m x i0.succ := (Finset.mem_filter.mp hi0_mem).2
        have hi0_ge : abscissa m x i0.castSucc ≤ hH.eigenvalues a := by
          by_cases h0 : i0.1 = 0
          · have : i0.castSucc = 0 := Fin.ext (by simp [h0])
            rw [this, abscissa_zero]; linarith [hlam.1]
          · let j : Fin (m + 1) := ⟨i0.1 - 1, by omega⟩
            have hj_lt : j < i0 :=
              Fin.lt_def.mpr (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos)
            have hj_not : j ∉ T := fun hjT ↦ not_lt_of_ge (T.min'_le j hjT) hj_lt
            have hj_ge : abscissa m x j.succ ≤ hH.eigenvalues a := by
              simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj_not
              exact hj_not
            have hjsucc : j.succ = i0.castSucc := Fin.ext (by simp [j]; omega)
            rwa [hjsucc] at hj_ge
        refine ⟨i0, ?_, ?_⟩
        · simp only [rQEEPBin_eq]
          split_ifs
          · exact ⟨hi0_ge, hi0_lt⟩
          · exact ⟨hi0_ge, hi0_lt.le⟩
        · intro i hi
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hilt : i.1 < m := by omega
            simp only [rQEEPBin_eq, hilt, ite_true] at hi
            have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.2⟩
            exact not_lt_of_ge (T.min'_le i hiT) hlt
          · have hmono : abscissa m x i0.succ ≤ abscissa m x i.castSucc :=
              abscissa_mono hm hx (Fin.le_iff_val_le_val.mpr (by simp; omega))
            simp only [rQEEPBin_eq] at hi
            split_ifs at hi <;> linarith [hi.1]
      · have hall_ge : ∀ i : Fin (m + 1), abscissa m x i.succ ≤ hH.eigenvalues a := by
          intro i
          have hi_not : i ∉ T := fun hiT ↦ hT ⟨i, hiT⟩
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi_not
          exact hi_not
        refine ⟨Fin.last m, ?_, ?_⟩
        · simp only [rQEEPBin_eq, Fin.val_last, lt_self_iff_false, ite_false, Set.mem_Icc]
          have hhi : abscissa m x (Fin.last m).succ = 1 / 2 := by
            have : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
            rw [this, abscissa_last]
          have hlo : abscissa m x (Fin.last m).castSucc ≤ hH.eigenvalues a := by
            by_cases hm1 : m = 0
            · omega
            · let j : Fin (m + 1) := ⟨m - 1, by omega⟩
              have hj : j.succ = (Fin.last m).castSucc := Fin.ext (by simp [j]; omega)
              rw [← hj]; exact hall_ge j
          exact ⟨hlo, by linarith [hlam.2]⟩
        · intro i hi
          by_contra hne
          have hilt : i.1 < m := by
            have : i.1 ≤ m := by omega
            have : i.1 ≠ m := fun h ↦ hne (Fin.ext h)
            omega
          simp only [rQEEPBin_eq, hilt, ite_true] at hi
          linarith [hall_ge i, hi.2]
    have hsum_card :
        ∑ i : Fin (m + 1),
          (Finset.univ.filter fun a : Fin Q → Bool ↦ hH.eigenvalues a ∈ rQEEPBin m x i).card =
          2 ^ Q := by
      have h1 :
          ∑ i : Fin (m + 1),
            (Finset.univ.filter fun a : Fin Q → Bool ↦ hH.eigenvalues a ∈ rQEEPBin m x i).card =
          ∑ a : Fin Q → Bool,
            ((Finset.univ : Finset (Fin (m + 1))).filter
              fun i ↦ hH.eigenvalues a ∈ rQEEPBin m x i).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      rw [h1]
      have heach : ∀ a : Fin Q → Bool,
          ((Finset.univ : Finset (Fin (m + 1))).filter
            fun i ↦ hH.eigenvalues a ∈ rQEEPBin m x i).card = 1 := by
        intro a
        obtain ⟨i0, hi0, huniq⟩ := hpart a
        rw [Finset.card_eq_one]
        refine ⟨i0, ?_⟩
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hi ↦ huniq i hi, fun h ↦ h ▸ hi0⟩
      simp [heach]
    have hcast :
        ∑ i : Fin (m + 1), trueBinCount H hH m x i =
          ((∑ i : Fin (m + 1),
            (Finset.univ.filter fun a : Fin Q → Bool ↦ hH.eigenvalues a ∈ rQEEPBin m x i).card :
              ℕ) : ℝ) := by
      simp [trueBinCount_eq]
    rw [hcast, hsum_card]
    norm_cast

/-- Exact parameter-inversion identity for `Δ` (`eq:Delta`, `main.tex:614`):
`ε = Δ / (16 * 2^Q) ↔ Δ = 2^Q * 16 * ε`. -/
theorem rQEEP_delta_eq (Q : ℕ) (Δ ε : ℝ) :
    ε = Δ / (16 * (2 ^ Q : ℝ)) ↔ Δ = (2 ^ Q : ℝ) * 16 * ε := by
  have h : (16 * (2 ^ Q : ℝ)) ≠ 0 := by positivity
  constructor
  · intro h1; rw [h1]; field_simp [h]
  · intro h2; rw [h2]; field_simp [h]

/-- Exact parameter-inversion identity for `m` (`eq:m`, `main.tex:613`):
for `Δ > 0`, `η = Δ / (12 (m + 1)² 2^Q)`, and `ε = Δ / (16 · 2^Q)`,
`m = √(4 ε / (3 η)) - 1`. -/
theorem rQEEP_m_eq (Q m : ℕ) {Δ η ε : ℝ} (hΔ : 0 < Δ)
    (hη : η = Δ / (12 * ((m + 1 : ℕ) : ℝ) ^ 2 * (2 ^ Q : ℝ)))
    (hε : ε = Δ / (16 * (2 ^ Q : ℝ))) :
    (m : ℝ) = Real.sqrt (4 * ε / (3 * η)) - 1 := by
  have h2Q : (2 ^ Q : ℝ) ≠ 0 := by positivity
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hratio : 4 * ε / (3 * η) = ((m + 1 : ℕ) : ℝ) ^ 2 := by
    rw [hη, hε]
    field_simp [hΔ.ne', h2Q, hm1]
    ring
  rw [hratio, Real.sqrt_sq (Nat.cast_nonneg (m + 1))]
  push_cast
  ring

/-- Paper's confidence-amplification inequality (`main.tex:932`): for `0 < c < 1`,
`(1 - c / 2) ^ ⌈log (1 - c) / log (1 - c / 2)⌉ ≤ 1 - c`. -/
theorem paper_round_count_ineq {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (1 - c / 2) ^ (Nat.ceil (Real.log (1 - c) / Real.log (1 - c / 2))) ≤ 1 - c := by
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
  have h1c2_pos : 0 < 1 - c / 2 := by linarith
  have h1c2_lt1 : 1 - c / 2 < 1 := by linarith
  have hlog_neg : Real.log (1 - c / 2) < 0 := Real.log_neg h1c2_pos h1c2_lt1
  set K : ℕ := Nat.ceil (Real.log (1 - c) / Real.log (1 - c / 2))
  have hK_ge : Real.log (1 - c) / Real.log (1 - c / 2) ≤ (K : ℝ) := Nat.le_ceil _
  have hmul : (K : ℝ) * Real.log (1 - c / 2) ≤ Real.log (1 - c) :=
    (div_le_iff_of_neg hlog_neg).mp hK_ge
  have hexp := Real.exp_le_exp.mpr hmul
  rw [Real.exp_log h1c_pos, Real.exp_nat_mul, Real.exp_log h1c2_pos] at hexp
  exact hexp

/-- Non-degenerate intended-domain witness for `RQEEP`: a 1-qubit Hamiltonian
`H = (1 / 4) • Z` with `m = 2`, `Δ = 1 / 2`, `cos²` indicator, and `K = 2` classical rounds,
satisfying all hypotheses of `lem_exp_repaired` and `thm_rQEEP_multiround_classical_prob`. -/
theorem exists_rQEEP_witness :
    let H : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
      Matrix.diagonal fun x ↦ if x 0 then (-1 / 4 : ℂ) else (1 / 4 : ℂ)
    let η : ℝ := (1 / 2 : ℝ) / (12 * ((2 + 1 : ℕ) : ℝ) ^ 2 * (2 ^ 1 : ℝ))
    ∃ hH : H.IsHermitian,
      (∀ a, |hH.eigenvalues a| ≤ 1 / 2) ∧
      QEEPIndicator η (cosSqIndicator η) ∧
      2 * η < 2 / (2 : ℝ) ∧
      (1 - (1 / 2 : ℝ≥0∞) ^ 2) ≤
        rQEEPMultiRoundMeasure 2 2
          {xs | ∃ r : Fin 2,
            rQEEPGap 1 2
              (fun j ↦ qeepIdealProb H (maximallyMixed 1) hH (cosSqIndicator η) η j)
              η (xs r) ≤ 1 / 2} := by
  intro H η
  have hH : H.IsHermitian := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      cases hx0 : x 0 <;> simp [H, Matrix.conjTranspose_apply, hx0]
    · simp [H, Matrix.conjTranspose_apply, hxy, Ne.symm hxy]
  have hspec : ∀ a, |hH.eigenvalues a| ≤ 1 / 2 := by
    intro a
    -- For diagonal `H` with entries `±1/4`, every eigenvalue equals `1/4` or `-1/4`.
    have hv := hH.toEuclideanLin_eigenvectorBasis a
    have hnorm := hH.eigenvectorBasis.orthonormal.1 a
    have hne : ∃ x : Fin 1 → Bool, (hH.eigenvectorBasis a).ofLp x ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : hH.eigenvectorBasis a = 0 := by
        ext x; exact hall x
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    rcases hne with ⟨x, hx⟩
    have hx_eq := congrArg (fun v : EuclideanSpace ℂ (Fin 1 → Bool) ↦ v.ofLp x) hv
    change (H *ᵥ (hH.eigenvectorBasis a).ofLp) x =
      (hH.eigenvalues a : ℂ) * (hH.eigenvectorBasis a).ofLp x at hx_eq
    simp only [H, Matrix.mulVec_diagonal] at hx_eq
    have hval : (hH.eigenvalues a : ℂ) = if x 0 then (-1 / 4 : ℂ) else (1 / 4 : ℂ) :=
      (mul_right_cancel₀ hx hx_eq).symm
    cases hx0 : x 0 <;> simp only [hx0, Bool.false_eq_true, ite_false, ite_true] at hval
    · have hr : hH.eigenvalues a = 1 / 4 :=
        Complex.ofReal_injective (by simpa [Complex.ofReal_div] using hval)
      rw [hr]; norm_num
    · have hr : hH.eigenvalues a = -1 / 4 :=
        Complex.ofReal_injective (by simpa [Complex.ofReal_div] using hval)
      rw [hr]; norm_num
  have hη_pos : 0 < η := by dsimp [η]; norm_num
  have hf : QEEPIndicator η (cosSqIndicator η) := cosSqIndicator_isQEEPIndicator hη_pos
  refine ⟨hH, hspec, hf, by dsimp [η]; norm_num, ?_⟩
  exact thm_rQEEP_multiround_classical_prob (Q := 1) (m := 2) (K := 2) (by omega) hH hspec
    (by norm_num) hf

end Papers.arxiv_2110_13584
