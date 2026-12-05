module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonious M. Girgis, Deepesh Data, Suhas
   Diggavi, "Renyi Differential Privacy of the Subsampled Shuffle Model in Distributed
   Learning", arXiv:2107.08763 (v1), https://arxiv.org/abs/2107.08763. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_08763.TernaryConvexity
public import PaperLib.Probability.Distributions.BinomialSampling
public import PaperLib.Probability.Moments.SubGaussianMoments

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Special-Case Moment Bounds and Ternary $|\chi|^\alpha$-DP of the Shuffle Mechanism

This module formalizes the Pearson–Vajda decomposition, sub-Gaussian multinomial likelihood-ratio
moment bounds on constant-prefix datasets, and the full ternary $|\chi|^\alpha$-differential
privacy guarantee of the $k$-client shuffle mechanism for Girgis, Data, and Diggavi, *Renyi
Differential Privacy of the Subsampled Shuffle Model in Distributed Learning*
(`arXiv:2107.08763v1`).

## Main declarations

- `Papers.arxiv_2107_08763.abs_add_rpow_le`,
  `Papers.arxiv_2107_08763.ternaryChiDiv_le_sum_pearsons`:
  $|x + y|^\alpha \le 2^{\alpha - 1}(|x|^\alpha + |y|^\alpha)$ for $\alpha \ge 1$ and the induced
  decomposition of ternary $|\chi|^\alpha$-divergence into two Pearson–Vajda
  $|\chi|^\alpha$-divergences.
- `Papers.arxiv_2107_08763.pearsonVajda_same_le`,
  `Papers.arxiv_2107_08763.ternaryChiDiv_same_le`:
  Pearson–Vajda and ternary $|\chi|^\alpha$-divergence bounds on constant-prefix datasets via
  sub-Gaussian $L^\alpha$ moment bounds.
- `Papers.arxiv_2107_08763.kBar`, `Papers.arxiv_2107_08763.shuffleTernaryBound`,
  `Papers.arxiv_2107_08763.ternaryChiDiv_shuffleMech_le`,
  `Papers.arxiv_2107_08763.isTernaryChiDP_shuffleMech`:
  effective sample size $\overline{k}$, ternary $|\chi|^\alpha$-divergence bound, and
  $\zeta$-ternary $|\chi|^\alpha$-DP of `shuffleMech R`.

## Source correspondence

From `arXiv:2107.08763v1`:
- `ternary_DP_shuffle.tex:171-184` (``, Lemma 6):
  `abs_add_rpow_le`.
- `ternary_DP_shuffle.tex:187-199` (``, Corollary 1 & Remark 3):
  `ternaryChiDiv_le_sum_pearsons`.
- `ternary_DP_shuffle.tex:202-211` (``, Lemma 7):
  `pearsonVajda_same_le`.
- `ternary_DP_shuffle.tex:23-33, 212-223` (``, Theorem 6):
  `ternaryChiDiv_same_le`.
- `general_case.tex:13-23`, `app_ternary_special_case_DD.tex:4-32`
  (``, Theorem 4 / Appendix B):
  `kBar`, `shuffleTernaryBound`, `ternaryChiDiv_shuffleMech_le`, `isTernaryChiDP_shuffleMech`.

## Formalization Notes

- `app_ternary_special_case_DD.tex:32` (Appendix B): writes $E_0 = (e^{\varepsilon_0} -
  e^{-\varepsilon_0})^\alpha$ with `=` instead of `≤` (see
  `counterexample_lem_Em_decreasing_typo_and_E0_eq` in `Errata.lean`);
  `ternaryChiDiv_special_zero_le` and `ternaryChiDiv_shuffleMech_le` prove the upper bound
  $E_0 \le (e^{\varepsilon_0} - e^{-\varepsilon_0})^\alpha$.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2107_08763

variable {X : Type*}

section TriangleCor

/-- Convexity power inequality: for all $x, y \in \mathbb{R}$ and $\alpha \ge 1$,
$|x + y|^\alpha \le 2^{\alpha - 1}(|x|^\alpha + |y|^\alpha)$. -/
theorem abs_add_rpow_le (x y : ℝ) {α : ℝ} (hα : 1 ≤ α) :
    |x + y| ^ α ≤ 2 ^ (α - 1) * (|x| ^ α + |y| ^ α) := by
  have hα0 : 0 ≤ α := by linarith
  have hconv := convexOn_rpow hα
  have hmid :
      ((1 / 2 : ℝ) * |x| + (1 / 2 : ℝ) * |y|) ^ α ≤
        (1 / 2 : ℝ) * |x| ^ α + (1 / 2 : ℝ) * |y| ^ α := by
    simpa [smul_eq_mul] using
      hconv.2 (Set.mem_Ici.mpr (abs_nonneg x)) (Set.mem_Ici.mpr (abs_nonneg y))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have htri : |x + y| ≤ 2 * ((1 / 2 : ℝ) * |x| + (1 / 2 : ℝ) * |y|) := by
    linarith [abs_add_le x y]
  calc
    |x + y| ^ α
      ≤ (2 * ((1 / 2 : ℝ) * |x| + (1 / 2 : ℝ) * |y|)) ^ α :=
        Real.rpow_le_rpow (abs_nonneg _) htri hα0
    _ = 2 ^ α * ((1 / 2 : ℝ) * |x| + (1 / 2 : ℝ) * |y|) ^ α :=
        Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 2 ^ α * ((1 / 2 : ℝ) * |x| ^ α + (1 / 2 : ℝ) * |y| ^ α) :=
        mul_le_mul_of_nonneg_left hmid (Real.rpow_nonneg (by norm_num) _)
    _ = (2 ^ α / 2) * (|x| ^ α + |y| ^ α) := by ring
    _ = 2 ^ (α - 1) * (|x| ^ α + |y| ^ α) := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]

/-- Pearson–Vajda decomposition of ternary $|\chi|^\alpha$-divergence: for any $\alpha \ge 1$ and
distributions $P, Q, R$ (`IsProbDist R`),
$D_{|\chi|^\alpha}(P, Q \Vert R) \le 2^{\alpha - 1}(D_{|\chi|^\alpha}(P, R \Vert R) +
D_{|\chi|^\alpha}(Q, R \Vert R))$. -/
theorem ternaryChiDiv_le_sum_pearsons {Ω : Type*} [Fintype Ω] {α : ℝ} (hα : 1 ≤ α)
    {P Q R : Ω → ℝ} (hR : IsProbDist R) :
    ternaryChiDiv α P Q R ≤
      ENNReal.ofReal (2 ^ (α - 1)) * (ternaryChiDiv α P R R + ternaryChiDiv α Q R R) := by
  classical
  simp only [ternaryChiDiv_def, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases hR0 : R ω = 0
  · have h2pos : ENNReal.ofReal (2 ^ (α - 1)) ≠ 0 := by positivity
    by_cases hPQ : P ω = Q ω
    · simp [hR0, hPQ]
    · by_cases hP0 : P ω = 0
      · have hQ0 : Q ω ≠ 0 := fun hQ0 ↦ hPQ (hP0.trans hQ0.symm)
        simp [hR0, hP0, hQ0, h2pos]
      · simp [hR0, hP0, h2pos]
  · have hRpos : 0 < R ω := lt_of_le_of_ne (hR.nonneg ω) (Ne.symm hR0)
    have hden_pos : 0 < R ω ^ (α - 1) := Real.rpow_pos_of_pos hRpos _
    simp only [hR0, ↓reduceIte]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnum : |P ω - Q ω| ^ α ≤ 2 ^ (α - 1) * (|P ω - R ω| ^ α + |Q ω - R ω| ^ α) := by
      have heq : P ω - Q ω = (P ω - R ω) + (R ω - Q ω) := by ring
      rw [heq]
      simpa only [abs_sub_comm (R ω) (Q ω)] using abs_add_rpow_le (P ω - R ω) (R ω - Q ω) hα
    calc
      |P ω - Q ω| ^ α / R ω ^ (α - 1)
        ≤ (2 ^ (α - 1) * (|P ω - R ω| ^ α + |Q ω - R ω| ^ α)) / R ω ^ (α - 1) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
      _ = 2 ^ (α - 1) * (|P ω - R ω| ^ α / R ω ^ (α - 1) + |Q ω - R ω| ^ α / R ω ^ (α - 1)) := by
          ring

end TriangleCor

section SpecialCaseMoments

private lemma shuffleMech_special_zero_imp {B m : ℕ} {ε₀ : ℝ} {R : X → Fin B → ℝ}
    (hR : IsDiscreteMarkovKernel R) (hLDP : isLocalDP R ε₀) (d d' : X)
    {h : histogramSet B (m + 1)}
    (h0 : shuffleMech R (specialDataset m d d) h = 0) :
    shuffleMech R (specialDataset m d d') h = 0 := by
  have h_all_zero : ∀ y : Fin (m + 1) → Fin B,
      msgHistogram y = h.1 → ∏ i : Fin (m + 1), R (specialDataset m d d i) (y i) = 0 := by
    intro y hy
    have hsum :
        ∑ z ∈ Finset.univ.filter (fun z : Fin (m + 1) → Fin B ↦ msgHistogram z = h.1),
          ∏ i : Fin (m + 1), R (specialDataset m d d i) (z i) = 0 := by
      simpa only [shuffleMech_eq_prodShuffleDist, prodShuffleDist_def] using h0
    exact (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
      Finset.prod_nonneg fun i _ ↦ (hR _).nonneg _).mp hsum y
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
  simp only [shuffleMech_eq_prodShuffleDist, prodShuffleDist_def]
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  obtain ⟨i, _, hi0⟩ := Finset.prod_eq_zero_iff.mp (h_all_zero y (Finset.mem_filter.mp hy).2)
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  have hle : R (specialDataset m d d' i) (y i) ≤
      Real.exp ε₀ * R (specialDataset m d d i) (y i) :=
    isLocalDP_pointwise hLDP _ _ (y i)
  have hge : 0 ≤ R (specialDataset m d d' i) (y i) := (hR _).nonneg _
  linarith [show Real.exp ε₀ * R (specialDataset m d d i) (y i) = 0 by simp [hi0]]

/-- Conditioning on the last client's message `y (Fin.last m) = b` expresses
`shuffleMech R (specialDataset m d d') h` in terms of `m`-client multinomial weights. -/
lemma shuffleMech_special_eq_sum_last {B m : ℕ} {R : X → Fin B → ℝ}
    (hR : IsDiscreteMarkovKernel R) (d d' : X) (h : histogramSet B (m + 1)) :
    shuffleMech R (specialDataset m d d') h =
      ∑ b : Fin B,
        R d' b *
          (if 1 ≤ h.1 b then
            TauCeti.Probability.multinomialWeightReal
              (fun j : Fin B ↦ (⟨R d j, hR.nonneg d j⟩ : NNReal))
              (fun j : Fin B ↦ h.1 j - if j = b then 1 else 0)
          else 0) := by
  rw [shuffleMech_eq_prodShuffleDist, prodShuffleDist_def,
    ← Finset.sum_fiberwise_of_maps_to (g := fun y : Fin (m + 1) → Fin B ↦ y (Fin.last m))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : 1 ≤ h.1 b
  · simp only [hb, ↓reduceIte]
    have hsum_h : ∑ j : Fin B, h.1 j = m + 1 := mem_histogramSet_iff.mp h.2
    have hsum_h' : ∑ j : Fin B, (h.1 j - if j = b then 1 else 0) = m := by
      have hsub : ∀ j : Fin B, (if j = b then 1 else 0) ≤ h.1 j := fun j ↦ by
        split_ifs with hjb
        · subst hjb; exact hb
        · exact Nat.zero_le _
      rw [Finset.sum_tsub_distrib _ (fun j _ ↦ hsub j), hsum_h]
      simp
    let h' : histogramSet B m :=
      ⟨fun j : Fin B ↦ h.1 j - if j = b then 1 else 0, mem_histogramSet_iff.mpr hsum_h'⟩
    have hmult :
        TauCeti.Probability.multinomialWeightReal
          (fun j : Fin B ↦ (⟨R d j, hR.nonneg d j⟩ : NNReal)) h'.1 =
          prodShuffleDist (fun _ : Fin m ↦ R d) h' := by
      simpa only [shuffleMech_eq_prodShuffleDist] using
        (shuffleMech_const_eq_multinomialWeightReal hR d h').symm
    rw [hmult, prodShuffleDist_def, Finset.mul_sum]
    refine Finset.sum_bij
      (fun (y : Fin (m + 1) → Fin B) _ ↦ fun j : Fin m ↦ y j.castSucc)
      (fun y hy ↦ by
        obtain ⟨hy1, hyb⟩ := Finset.mem_filter.mp hy
        have hyh : msgHistogram y = h.1 := (Finset.mem_filter.mp hy1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        ext j
        have hcard_all :
            #(Finset.univ.filter (fun i : Fin (m + 1) ↦ y i = j)) =
              #(Finset.univ.filter (fun u : Fin m ↦ y u.castSucc = j)) +
                if y (Fin.last m) = j then 1 else 0 := by
          simp only [Finset.card_filter]
          exact Fin.sum_univ_castSucc (fun i : Fin (m + 1) ↦ if y i = j then (1 : ℕ) else 0)
        have hyhj : msgHistogram y j = h.1 j := congrFun hyh j
        rw [msgHistogram_apply, hcard_all, hyb] at hyhj
        rw [msgHistogram_apply]
        by_cases hjb : b = j
        · subst hjb; simp [h'] at hyhj ⊢; omega
        · have hjb' : j ≠ b := Ne.symm hjb
          simp [h', hjb, hjb'] at hyhj ⊢
          omega)
      (fun y₁ hy₁ y₂ hy₂ heq ↦ by
        have hy1b : y₁ (Fin.last m) = b := (Finset.mem_filter.mp hy₁).2
        have hy2b : y₂ (Fin.last m) = b := (Finset.mem_filter.mp hy₂).2
        funext i
        refine Fin.lastCases ?_ ?_ i
        · rw [hy1b, hy2b]
        · intro j; exact congrFun heq j)
      (fun y' hy' ↦ by
        have hy'h : msgHistogram y' = h'.1 := (Finset.mem_filter.mp hy').2
        refine ⟨Fin.lastCases b y', ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Fin.lastCases_last⟩
          ext j
          have hcard_all :
              #(Finset.univ.filter (fun i : Fin (m + 1) ↦ Fin.lastCases b y' i = j)) =
                #(Finset.univ.filter (fun u : Fin m ↦ y' u = j)) +
                  if b = j then 1 else 0 := by
            simp only [Finset.card_filter]
            simpa using Fin.sum_univ_castSucc
              (fun i : Fin (m + 1) ↦ if Fin.lastCases b y' i = j then (1 : ℕ) else 0)
          rw [msgHistogram_apply, hcard_all, ← msgHistogram_apply, hy'h]
          by_cases hjb : j = b
          · subst hjb; simp only [h', ↓reduceIte]; omega
          · have hjb' : b ≠ j := Ne.symm hjb
            simp [h', hjb, hjb']
        · funext j; simp)
      (fun y hy ↦ by
        have hyb : y (Fin.last m) = b := (Finset.mem_filter.mp hy).2
        rw [Fin.prod_univ_castSucc]
        have hlast : R (specialDataset m d d' (Fin.last m)) (y (Fin.last m)) = R d' b := by
          simp [specialDataset_def, hyb]
        rw [hlast, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp [specialDataset_def])
  · simp only [hb, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    obtain ⟨hy1, hyb⟩ := Finset.mem_filter.mp hy
    have hyh : msgHistogram y = h.1 := (Finset.mem_filter.mp hy1).2
    have hge : 1 ≤ h.1 b := by
      rw [← congrFun hyh b, msgHistogram_apply]
      exact Finset.card_pos.mpr ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyb⟩⟩
    exact absurd hge hb

/-- Multinomial step ratio: removing one item from a non-empty bin `b` multiplies
`multinomialWeightReal p h` by `(h b : ℝ) / ((m + 1 : ℝ) * p b)`. -/
private lemma multinomialWeightReal_sub_single_eq {B m : ℕ} {p : Fin B → NNReal}
    {h : Fin B → ℕ} (hsum : ∑ j : Fin B, h j = m + 1) {b : Fin B} (hb : 1 ≤ h b)
    (hpb : (p b : ℝ) ≠ 0) :
    TauCeti.Probability.multinomialWeightReal p (fun j : Fin B ↦ h j - if j = b then 1 else 0) =
      ((h b : ℝ) / ((m + 1 : ℝ) * (p b : ℝ))) * TauCeti.Probability.multinomialWeightReal p h := by
  let h' : Fin B → ℕ := fun j : Fin B ↦ h j - if j = b then 1 else 0
  have hsub : ∀ j : Fin B, (if j = b then 1 else 0) ≤ h j := fun j ↦ by
    split_ifs with hjb
    · subst hjb; exact hb
    · exact Nat.zero_le _
  have hsum' : ∑ j : Fin B, h' j = m := by
    rw [Finset.sum_tsub_distrib _ (fun j _ ↦ hsub j), hsum]
    simp
  have hfac_prod :
      (∏ j : Fin B, (h j).factorial) = h b * ∏ j : Fin B, (h' j).factorial := by
    have hsplit_h := Finset.mul_prod_erase Finset.univ (fun j : Fin B ↦ (h j).factorial)
      (Finset.mem_univ b)
    have hsplit_h' := Finset.mul_prod_erase Finset.univ (fun j : Fin B ↦ (h' j).factorial)
      (Finset.mem_univ b)
    rw [← hsplit_h, ← hsplit_h']
    have hb_fac : (h b).factorial = h b * (h' b).factorial := by
      have hhb' : h' b = h b - 1 := by simp [h']
      rw [hhb']
      conv_lhs => rw [← Nat.sub_add_cancel hb]
      rw [Nat.factorial_succ (h b - 1), Nat.sub_add_cancel hb]
    have hrest :
        ∏ j ∈ Finset.univ.erase b, (h j).factorial =
          ∏ j ∈ Finset.univ.erase b, (h' j).factorial := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
      simp [h', hjb]
    rw [hb_fac, hrest]
    ring
  have hmult_nat :
      h b * Nat.multinomial Finset.univ h = (m + 1) * Nat.multinomial Finset.univ h' := by
    have hs1 := Nat.multinomial_spec Finset.univ h
    have hs2 := Nat.multinomial_spec Finset.univ h'
    rw [hsum] at hs1
    rw [hsum'] at hs2
    have hprod_pos : 0 < ∏ j : Fin B, (h' j).factorial :=
      Finset.prod_pos fun j _ ↦ Nat.factorial_pos _
    apply Nat.eq_of_mul_eq_mul_right hprod_pos
    calc
      h b * Nat.multinomial Finset.univ h * ∏ j : Fin B, (h' j).factorial
        = Nat.multinomial Finset.univ h * (h b * ∏ j : Fin B, (h' j).factorial) := by ring
      _ = Nat.multinomial Finset.univ h * ∏ j : Fin B, (h j).factorial := by rw [← hfac_prod]
      _ = (∏ i : Fin B, (h i).factorial) * Nat.multinomial Finset.univ h := mul_comm _ _
      _ = (m + 1).factorial := hs1
      _ = (m + 1) * m.factorial := Nat.factorial_succ m
      _ = (m + 1) * ((∏ i : Fin B, (h' i).factorial) * Nat.multinomial Finset.univ h') := by
            rw [← hs2]
      _ = (m + 1) * Nat.multinomial Finset.univ h' * ∏ j : Fin B, (h' j).factorial := by ring
  have hpow_prod :
      (∏ j : Fin B, (p j : ℝ) ^ h j) = (p b : ℝ) * ∏ j : Fin B, (p j : ℝ) ^ h' j := by
    have hsplit_h := Finset.mul_prod_erase Finset.univ (fun j : Fin B ↦ (p j : ℝ) ^ h j)
      (Finset.mem_univ b)
    have hsplit_h' := Finset.mul_prod_erase Finset.univ (fun j : Fin B ↦ (p j : ℝ) ^ h' j)
      (Finset.mem_univ b)
    rw [← hsplit_h, ← hsplit_h']
    have hb_pow : (p b : ℝ) ^ h b = (p b : ℝ) * (p b : ℝ) ^ h' b := by
      have hhb' : h' b = h b - 1 := by simp [h']
      rw [hhb']
      conv_lhs => rw [← Nat.sub_add_cancel hb]
      rw [pow_succ']
    have hrest :
        ∏ j ∈ Finset.univ.erase b, (p j : ℝ) ^ h j =
          ∏ j ∈ Finset.univ.erase b, (p j : ℝ) ^ h' j := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
      simp [h', hjb]
    rw [hb_pow, hrest]
    ring
  have hmult_real :
      (Nat.multinomial Finset.univ h' : ℝ) =
        ((h b : ℝ) / (m + 1 : ℝ)) * (Nat.multinomial Finset.univ h : ℝ) := by
    have hcast : (h b : ℝ) * (Nat.multinomial Finset.univ h : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (Nat.multinomial Finset.univ h' : ℝ) := by exact_mod_cast hmult_nat
    push_cast at hcast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm1]
    linarith
  rw [TauCeti.Probability.multinomialWeightReal_def p h',
    TauCeti.Probability.multinomialWeightReal_def p h, hmult_real, hpow_prod]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm1, hpb]

/-- Exact likelihood-ratio formula on special neighboring datasets: whenever
`shuffleMech R (specialDataset m d d) h > 0`,
`(shuffleMech R (specialDataset m d d') h) / (shuffleMech R (specialDataset m d d) h) - 1`
equals `(1 / (m + 1 : ℝ)) * ∑ b : Fin B, (h.1 b : ℝ) * (R d' b / R d b - 1)`. -/
private lemma shuffleMech_special_ratio_sub_one {B m : ℕ} {R : X → Fin B → ℝ}
    (hR : IsDiscreteMarkovKernel R) (d d' : X) {h : histogramSet B (m + 1)}
    (hpos : 0 < shuffleMech R (specialDataset m d d) h) :
    shuffleMech R (specialDataset m d d') h / shuffleMech R (specialDataset m d d) h - 1 =
      (1 / ((m + 1 : ℕ) : ℝ)) *
        ∑ b : Fin B, (h.1 b : ℝ) * (if R d b = 0 then 0 else R d' b / R d b - 1) := by
  have hsum_h : ∑ j : Fin B, h.1 j = m + 1 := mem_histogramSet_iff.mp h.2
  let pNN : Fin B → NNReal := fun j : Fin B ↦ ⟨R d j, hR.nonneg d j⟩
  have hD0_mult :
      shuffleMech R (specialDataset m d d) h =
        TauCeti.Probability.multinomialWeightReal pNN h.1 := by
    have heq : specialDataset m d d = fun _ : Fin (m + 1) ↦ d := by
      funext i; refine Fin.lastCases ?_ ?_ i <;> simp [specialDataset_def]
    rw [heq, shuffleMech_const_eq_multinomialWeightReal hR d h]
  have hp_pos : ∀ b : Fin B, 1 ≤ h.1 b → 0 < R d b := by
    intro b hb
    by_contra hle
    push Not at hle
    have h0 : R d b = 0 := le_antisymm hle ((hR d).nonneg b)
    have hmult0 : TauCeti.Probability.multinomialWeightReal pNN h.1 = 0 := by
      rw [TauCeti.Probability.multinomialWeightReal_def]
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ b) ?_)
      have hp0 : (pNN b : ℝ) = 0 := h0
      rw [hp0, zero_pow (by omega)]
    linarith [hD0_mult ▸ hpos]
  rw [shuffleMech_special_eq_sum_last hR d d' h]
  have hterm : ∀ b : Fin B,
      R d' b *
        (if 1 ≤ h.1 b then
          TauCeti.Probability.multinomialWeightReal pNN
            (fun j : Fin B ↦ h.1 j - if j = b then 1 else 0)
        else 0) =
      shuffleMech R (specialDataset m d d) h *
        (((h.1 b : ℝ) / ((m + 1 : ℕ) : ℝ)) * (if R d b = 0 then 0 else R d' b / R d b)) := by
    intro b
    by_cases hb : 1 ≤ h.1 b
    · have hpb : 0 < R d b := hp_pos b hb
      have hpNNb : (pNN b : ℝ) ≠ 0 := hpb.ne'
      simp only [hb, hpb.ne', ↓reduceIte]
      rw [multinomialWeightReal_sub_single_eq hsum_h hb hpNNb, ← hD0_mult]
      change R d' b * (((h.1 b : ℝ) / ((m + 1 : ℝ) * R d b)) *
        shuffleMech R (specialDataset m d d) h) = _
      push_cast
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm1, hpb.ne']
    · have hb0 : h.1 b = 0 := by omega
      simp [hb0]
  rw [Finset.sum_congr rfl (fun b _ ↦ hterm b), ← Finset.mul_sum]
  rw [mul_div_cancel_left₀ _ hpos.ne']
  have hsum_weights :
      ∑ b : Fin B, ((h.1 b : ℝ) / ((m + 1 : ℕ) : ℝ)) = 1 := by
    rw [← Finset.sum_div]
    have hcast : ∑ b : Fin B, (h.1 b : ℝ) = ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hsum_h
    rw [hcast, div_self (by positivity)]
  calc
    (∑ b : Fin B, ((h.1 b : ℝ) / ((m + 1 : ℕ) : ℝ)) *
        (if R d b = 0 then 0 else R d' b / R d b)) - 1
      = (∑ b : Fin B, ((h.1 b : ℝ) / ((m + 1 : ℕ) : ℝ)) *
          (if R d b = 0 then 0 else R d' b / R d b)) -
        ∑ b : Fin B, ((h.1 b : ℝ) / ((m + 1 : ℕ) : ℝ)) := by rw [hsum_weights]
    _ = ∑ b : Fin B, ((h.1 b : ℝ) / ((m + 1 : ℕ) : ℝ)) *
          ((if R d b = 0 then 0 else R d' b / R d b) - 1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
    _ = (1 / ((m + 1 : ℕ) : ℝ)) *
          ∑ b : Fin B, (h.1 b : ℝ) * (if R d b = 0 then 0 else R d' b / R d b - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hpb : R d b = 0
        · have hb0 : h.1 b = 0 := by
            by_contra hne
            exact (hp_pos b (Nat.one_le_iff_ne_zero.mpr hne)).ne' hpb
          simp [hpb, hb0]
        · simp only [hpb, ↓reduceIte]
          ring

/-- Expressing the histogram expectation `∑ h, shuffleMech R (specialDataset m d d) h * f h`
as a Bochner integral over the i.i.d. product measure `μ_prod = (R d)^⊗(m + 1)` on
`Fin (m + 1) → Fin B`. -/
private lemma sum_shuffleMech_const_mul_eq_integral_pi {B m : ℕ} {R : X → Fin B → ℝ}
    (hR : IsDiscreteMarkovKernel R) (d : X) (f : histogramSet B (m + 1) → ℝ) :
    ∑ h : histogramSet B (m + 1), shuffleMech R (specialDataset m d d) h * f h =
      ∫ y : Fin (m + 1) → Fin B,
        f ⟨msgHistogram y, msgHistogram_mem_histogramSet y⟩
        ∂(Measure.pi fun _ : Fin (m + 1) ↦ (hR d).toPMF.toMeasure) := by
  classical
  let μ0 : Measure (Fin B) := (hR d).toPMF.toMeasure
  have : IsProbabilityMeasure μ0 := PMF.toMeasure.isProbabilityMeasure _
  let μprod : Measure (Fin (m + 1) → Fin B) := Measure.pi fun _ : Fin (m + 1) ↦ μ0
  have hpi_sing : ∀ y : Fin (m + 1) → Fin B,
      μprod.real {y} = ∏ i : Fin (m + 1), R d (y i) := by
    intro y
    have hset : ({y} : Set (Fin (m + 1) → Fin B)) =
        Set.pi Set.univ fun i : Fin (m + 1) ↦ ({y i} : Set (Fin B)) := by
      ext z; simp [funext_iff]
    rw [Measure.real, hset, Measure.pi_pi]
    simp [ENNReal.toReal_prod, μ0, ENNReal.toReal_ofReal ((hR d).nonneg _)]
  have hint :
      ∫ y : Fin (m + 1) → Fin B, f ⟨msgHistogram y, msgHistogram_mem_histogramSet y⟩ ∂μprod =
        ∑ y : Fin (m + 1) → Fin B,
          (∏ i : Fin (m + 1), R d (y i)) * f ⟨msgHistogram y, msgHistogram_mem_histogramSet y⟩ := by
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [smul_eq_mul, hpi_sing]
  rw [hint, ← Finset.sum_fiberwise_of_maps_to
    (g := fun y : Fin (m + 1) → Fin B ↦
      (⟨msgHistogram y, msgHistogram_mem_histogramSet y⟩ : histogramSet B (m + 1)))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have heq_ds : specialDataset m d d = fun _ : Fin (m + 1) ↦ d := by
    funext i; refine Fin.lastCases ?_ ?_ i <;> simp [specialDataset_def]
  rw [heq_ds, shuffleMech_eq_prodShuffleDist, prodShuffleDist_def, Finset.sum_mul]
  refine Finset.sum_bij
    (fun y _ ↦ y)
    (fun y hy ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Subtype.ext (Finset.mem_filter.mp hy).2⟩)
    (fun _ _ _ _ h ↦ h)
    (fun y hy ↦ ⟨y, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, congrArg Subtype.val (Finset.mem_filter.mp hy).2⟩, rfl⟩)
    (fun y hy ↦ congrArg (fun x ↦ (∏ i : Fin (m + 1), R d (y i)) * f x)
      (Subtype.ext (Finset.mem_filter.mp hy).2.symm))

/-- Pearson–Vajda $|\chi|^\alpha$-divergence moment bound on constant-prefix neighboring datasets:
for any `m : ℕ` (representing dataset size `m + 1`), `0 ≤ ε₀`, `2 ≤ α`, and `ε₀`-LDP
discrete Markov kernel `R`,
$$D_{|\chi|^\alpha}(\mathcal{M}_{\mathrm{sh}}(\mathcal{D}'_{m+1}),
\mathcal{M}_{\mathrm{sh}}(\mathcal{D}_{m+1}) \Vert \mathcal{M}_{\mathrm{sh}}(\mathcal{D}_{m+1}))
\le \begin{cases}
\frac{(e^{\varepsilon_0} - 1)^2}{(m + 1) e^{\varepsilon_0}} & \text{if } \alpha = 2, \\
\alpha \Gamma(\alpha / 2)
\left(\frac{(e^{2\varepsilon_0} - 1)^2}{2 (m + 1) e^{2\varepsilon_0}}\right)^{\alpha / 2}
& \text{otherwise.}
\end{cases}$$ -/
theorem pearsonVajda_same_le {B : ℕ} (m : ℕ) {ε₀ α : ℝ} (hε₀ : 0 ≤ ε₀) (hα : 2 ≤ α)
    {R : X → Fin B → ℝ} (hR : IsDiscreteMarkovKernel R) (hLDP : isLocalDP R ε₀)
    (d d' : X) :
    ternaryChiDiv α
      (shuffleMech R (specialDataset m d d'))
      (shuffleMech R (specialDataset m d d))
      (shuffleMech R (specialDataset m d d)) ≤
    ENNReal.ofReal
      (if α = 2 then
        (Real.exp ε₀ - 1) ^ 2 / (((m + 1 : ℕ) : ℝ) * Real.exp ε₀)
      else
        α * Real.Gamma (α / 2) *
          ((Real.exp (2 * ε₀) - 1) ^ 2 / (2 * ((m + 1 : ℕ) : ℝ) * Real.exp (2 * ε₀))) ^
            (α / 2)) := by
  classical
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  let D₀ := specialDataset m d d
  let D₁ := specialDataset m d d'
  have hD₀_nonneg : ∀ h : histogramSet B (m + 1), 0 ≤ shuffleMech R D₀ h :=
    (isDiscreteMarkovKernel_shuffleMech hR).nonneg D₀
  -- Rewrite ternaryChiDiv as a finite real sum over `histogramSet B (m + 1)`.
  have hchi_eq :
      ternaryChiDiv α (shuffleMech R D₁) (shuffleMech R D₀) (shuffleMech R D₀) =
        ENNReal.ofReal
          (∑ h : histogramSet B (m + 1),
            shuffleMech R D₀ h *
              (if shuffleMech R D₀ h = 0 then 0
              else |shuffleMech R D₁ h / shuffleMech R D₀ h - 1| ^ α)) := by
    rw [ternaryChiDiv_def, ENNReal.ofReal_sum_of_nonneg (fun h _ ↦ by
      by_cases h0 : shuffleMech R D₀ h = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        exact mul_nonneg (hD₀_nonneg h) (Real.rpow_nonneg (abs_nonneg _) _))]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    by_cases h0 : shuffleMech R D₀ h = 0
    · have h10 : shuffleMech R D₁ h = 0 := shuffleMech_special_zero_imp hR hLDP d d' h0
      simp [h0, h10]
    · have hpos : 0 < shuffleMech R D₀ h := lt_of_le_of_ne (hD₀_nonneg h) (Ne.symm h0)
      simp only [h0, ↓reduceIte]
      congr 1
      have hsub : shuffleMech R D₁ h - shuffleMech R D₀ h =
          shuffleMech R D₀ h * (shuffleMech R D₁ h / shuffleMech R D₀ h - 1) := by
        field_simp [hpos.ne']
      rw [hsub, abs_mul, abs_of_pos hpos, Real.mul_rpow hpos.le (abs_nonneg _),
        Real.rpow_sub hpos, Real.rpow_one]
      have hrpow_pos : 0 < shuffleMech R D₀ h ^ α := Real.rpow_pos_of_pos hpos α
      field_simp [hpos.ne', hrpow_pos.ne']
  rw [hchi_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  -- Define the single-client centered likelihood ratio score `g b = R d' b / R d b - 1`.
  let g : Fin B → ℝ := fun b ↦ if R d b = 0 then 0 else R d' b / R d b - 1
  -- Express the sum as `∫ y, |(1/(m+1)) * ∑ i, g (y i)|^α ∂μprod`.
  have hsum_to_int :
      (∑ h : histogramSet B (m + 1),
        shuffleMech R D₀ h *
          (if shuffleMech R D₀ h = 0 then 0
          else |shuffleMech R D₁ h / shuffleMech R D₀ h - 1| ^ α)) =
      ∫ y : Fin (m + 1) → Fin B,
        |((1 / ((m + 1 : ℕ) : ℝ)) * ∑ i : Fin (m + 1), g (y i))| ^ α
        ∂(Measure.pi fun _ : Fin (m + 1) ↦ (hR d).toPMF.toMeasure) := by
    have h1 :
        (∑ h : histogramSet B (m + 1),
          shuffleMech R D₀ h *
            (if shuffleMech R D₀ h = 0 then 0
            else |shuffleMech R D₁ h / shuffleMech R D₀ h - 1| ^ α)) =
        ∑ h : histogramSet B (m + 1),
          shuffleMech R D₀ h *
            |((1 / ((m + 1 : ℕ) : ℝ)) * ∑ b : Fin B, (h.1 b : ℝ) * g b)| ^ α := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      by_cases h0 : shuffleMech R D₀ h = 0
      · simp [h0]
      · have hpos : 0 < shuffleMech R D₀ h := lt_of_le_of_ne (hD₀_nonneg h) (Ne.symm h0)
        simp only [h0, ↓reduceIte]
        rw [shuffleMech_special_ratio_sub_one hR d d' hpos]
    rw [h1, sum_shuffleMech_const_mul_eq_integral_pi hR d]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hhist_sum :
        ∑ b : Fin B, ((msgHistogram y b : ℝ) * g b) = ∑ i : Fin (m + 1), g (y i) := by
      simp_rw [msgHistogram_apply, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, Finset.sum_mul, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ by simp
    exact congrArg (fun x ↦ |((1 / ((m + 1 : ℕ) : ℝ)) * x)| ^ α) hhist_sum
  rw [hsum_to_int]
  -- Properties of `g` under `μ0 = (hR d).toPMF.toMeasure`.
  let μ0 : Measure (Fin B) := (hR d).toPMF.toMeasure
  have : IsProbabilityMeasure μ0 := PMF.toMeasure.isProbabilityMeasure _
  let μprod : Measure (Fin (m + 1) → Fin B) := Measure.pi fun _ : Fin (m + 1) ↦ μ0
  have : IsProbabilityMeasure μprod := Measure.pi.instIsProbabilityMeasure _
  have hg_bounds : ∀ b : Fin B, R d b ≠ 0 →
      g b ∈ Set.Icc (Real.exp (-ε₀) - 1) (Real.exp ε₀ - 1) := by
    intro b hpb0
    have hpb : 0 < R d b := lt_of_le_of_ne ((hR d).nonneg b) (Ne.symm hpb0)
    have hupper : R d' b / R d b ≤ Real.exp ε₀ :=
      (div_le_iff₀ hpb).mpr (isLocalDP_pointwise hLDP d' d b)
    have hlower : Real.exp (-ε₀) ≤ R d' b / R d b := by
      have h1 : R d b ≤ Real.exp ε₀ * R d' b := isLocalDP_pointwise hLDP d d' b
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos ε₀), div_mul_eq_mul_div,
        le_div_iff₀ hpb]
      linarith
    simp only [g, hpb0, ↓reduceIte, Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩
  have hg_zero_if : ∀ b : Fin B, R d b = 0 → R d' b = 0 := by
    intro b hpb0
    have hle := isLocalDP_pointwise hLDP d' d b
    rw [hpb0, mul_zero] at hle
    exact le_antisymm hle ((hR d').nonneg b)
  have hg_mean : ∫ b : Fin B, g b ∂μ0 = 0 := by
    rw [integral_fintype Integrable.of_finite]
    have hterm : ∀ b : Fin B, (μ0.real {b}) • g b = R d' b - R d b := fun b ↦ by
      rw [smul_eq_mul, IsProbDist.measureReal_toMeasure_toPMF_singleton]
      by_cases hpb0 : R d b = 0
      · simp [g, hpb0, hg_zero_if b hpb0]
      · simp only [g, hpb0, ↓reduceIte]
        field_simp [hpb0]
    simp_rw [hterm, Finset.sum_sub_distrib, (hR d').sum_eq_one, (hR d).sum_eq_one, sub_self]
  have hindep : iIndepFun (fun (i : Fin (m + 1)) (y : Fin (m + 1) → Fin B) ↦ g (y i)) μprod :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ (Measurable.of_discrete).aemeasurable
  have hint_eval : ∀ (i : Fin (m + 1)) (φ : Fin B → ℝ),
      ∫ y : Fin (m + 1) → Fin B, φ (y i) ∂μprod = ∫ b : Fin B, φ b ∂μ0 := by
    intro i φ
    have hmp : MeasurePreserving (Function.eval i) μprod μ0 :=
      measurePreserving_eval (fun _ : Fin (m + 1) ↦ μ0) i
    rw [← hmp.map_eq, integral_map (Measurable.of_discrete).aemeasurable
      (Measurable.of_discrete).aestronglyMeasurable]
  have hmean_i : ∀ i : Fin (m + 1),
      ∫ y : Fin (m + 1) → Fin B, g (y i) ∂μprod = 0 := fun i ↦
    (hint_eval i g).trans hg_mean
  split_ifs with hα2
  · -- Case `α = 2`: exact variance calculation via independence.
    subst hα2
    have hg_sq : ∫ b : Fin B, g b ^ 2 ∂μ0 ≤ (Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀ := by
      rw [integral_fintype Integrable.of_finite]
      have hterm_sq : ∀ b : Fin B,
          (μ0.real {b}) • g b ^ 2 ≤
            R d' b * (Real.exp ε₀ + Real.exp (-ε₀)) - 2 * R d' b := by
        intro b
        rw [smul_eq_mul, IsProbDist.measureReal_toMeasure_toPMF_singleton]
        by_cases hpb0 : R d b = 0
        · simp [g, hpb0, hg_zero_if b hpb0]
        · have hpb : 0 < R d b := lt_of_le_of_ne ((hR d).nonneg b) (Ne.symm hpb0)
          obtain ⟨hlo, hhi⟩ := hg_bounds b hpb0
          simp only [g, hpb0, ↓reduceIte] at hlo hhi ⊢
          set r := R d' b / R d b
          have hquad : 0 ≤ (r - Real.exp (-ε₀)) * (Real.exp ε₀ - r) :=
            mul_nonneg (by linarith) (by linarith)
          have h1_eq : Real.exp ε₀ * Real.exp (-ε₀) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have hr_sq : r ^ 2 ≤ r * (Real.exp ε₀ + Real.exp (-ε₀)) - 1 := by
            nlinarith
          have hrm1 : (r - 1) ^ 2 ≤ r * (Real.exp ε₀ + Real.exp (-ε₀)) - 2 * r := by
            linarith [show (r - 1) ^ 2 = r ^ 2 - 2 * r + 1 by ring]
          have hmul := mul_le_mul_of_nonneg_left hrm1 hpb.le
          have hrb : R d b * r = R d' b := mul_div_cancel₀ _ hpb0
          calc
            R d b * (r - 1) ^ 2
              ≤ R d b * (r * (Real.exp ε₀ + Real.exp (-ε₀)) - 2 * r) := hmul
            _ = (R d b * r) * (Real.exp ε₀ + Real.exp (-ε₀)) - 2 * (R d b * r) := by ring
            _ = R d' b * (Real.exp ε₀ + Real.exp (-ε₀)) - 2 * R d' b := by rw [hrb]
      calc
        ∑ b : Fin B, (μ0.real {b}) • g b ^ 2
          ≤ ∑ b : Fin B, (R d' b * (Real.exp ε₀ + Real.exp (-ε₀)) - 2 * R d' b) :=
            Finset.sum_le_sum fun b _ ↦ hterm_sq b
        _ = (∑ b : Fin B, R d' b) * (Real.exp ε₀ + Real.exp (-ε₀)) - 2 * ∑ b : Fin B, R d' b := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = Real.exp ε₀ + Real.exp (-ε₀) - 2 := by
            rw [(hR d').sum_eq_one, one_mul, mul_one]
        _ = (Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀ := by
            rw [Real.exp_neg]
            have hexp_ne : Real.exp ε₀ ≠ 0 := (Real.exp_pos ε₀).ne'
            field_simp [hexp_ne]
            ring
    have hsum_sq :
        ∫ y : Fin (m + 1) → Fin B, (∑ i : Fin (m + 1), g (y i)) ^ 2 ∂μprod =
          ∑ i : Fin (m + 1), ∫ y : Fin (m + 1) → Fin B, g (y i) ^ 2 ∂μprod := by
      have hint_prod : ∀ i j : Fin (m + 1), i ≠ j →
          ∫ y : Fin (m + 1) → Fin B, g (y i) * g (y j) ∂μprod = 0 := by
        intro i j hij
        let φ : Fin (m + 1) → Fin B → ℝ := fun u b ↦ if u = i ∨ u = j then g b else 1
        have hprod_fn : ∀ y : Fin (m + 1) → Fin B,
            g (y i) * g (y j) = ∏ u : Fin (m + 1), φ u (y u) := by
          intro y
          rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset (Fin (m + 1))))]
          · rw [Finset.prod_pair hij]
            simp [φ]
          · intro u _ hu
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
            simp [φ, hu.1, hu.2]
        simp_rw [hprod_fn]
        rw [MeasureTheory.integral_fintype_prod_eq_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simpa [φ] using hg_mean
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [integral_fintype Integrable.of_finite]
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm, Fintype.sum_eq_single i]
      · rw [integral_fintype Integrable.of_finite]
      · intro j hji
        have h0 := hint_prod i j hji.symm
        rw [integral_fintype Integrable.of_finite] at h0
        exact h0
    have hvar_i : ∀ i : Fin (m + 1),
        ∫ y : Fin (m + 1) → Fin B, g (y i) ^ 2 ∂μprod ≤
          (Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀ := fun i ↦
      (hint_eval i (fun b ↦ g b ^ 2)).trans_le hg_sq
    have hint_rewrite :
        ∫ y : Fin (m + 1) → Fin B,
          |((1 / ((m + 1 : ℕ) : ℝ)) * ∑ i : Fin (m + 1), g (y i))| ^ (2 : ℝ) ∂μprod =
        (1 / (((m + 1 : ℕ) : ℝ) ^ 2)) *
          ∫ y : Fin (m + 1) → Fin B, (∑ i : Fin (m + 1), g (y i)) ^ 2 ∂μprod := by
      have hfn : ∀ y : Fin (m + 1) → Fin B,
          |((1 / ((m + 1 : ℕ) : ℝ)) * ∑ i : Fin (m + 1), g (y i))| ^ (2 : ℝ) =
            (1 / (((m + 1 : ℕ) : ℝ) ^ 2)) * (∑ i : Fin (m + 1), g (y i)) ^ 2 := by
        intro y
        rw [Real.rpow_two, sq_abs, mul_pow, one_div, inv_pow, one_div]
      simp_rw [hfn, integral_const_mul]
    rw [hint_rewrite, hsum_sq]
    have hsum_le :
        (∑ i : Fin (m + 1), ∫ y : Fin (m + 1) → Fin B, g (y i) ^ 2 ∂μprod) ≤
          ((m + 1 : ℕ) : ℝ) * ((Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀) := by
      calc
        (∑ i : Fin (m + 1), ∫ y : Fin (m + 1) → Fin B, g (y i) ^ 2 ∂μprod)
          ≤ ∑ _i : Fin (m + 1), ((Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀) :=
            Finset.sum_le_sum fun i _ ↦ hvar_i i
        _ = ((m + 1 : ℕ) : ℝ) * ((Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀) := by
            simp [Finset.sum_const]
    calc
      (1 / (((m + 1 : ℕ) : ℝ) ^ 2)) *
          ∑ i : Fin (m + 1), ∫ y : Fin (m + 1) → Fin B, g (y i) ^ 2 ∂μprod
        ≤ (1 / (((m + 1 : ℕ) : ℝ) ^ 2)) *
            (((m + 1 : ℕ) : ℝ) * ((Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (Real.exp ε₀ - 1) ^ 2 / (((m + 1 : ℕ) : ℝ) * Real.exp ε₀) := by
          have hm1 : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
          field_simp [hm1]
  · -- Case `α ≠ 2` (so `α > 2`): apply `iIndepFun.rpow_integral_abs_rpow_sum_le_of_mem_Icc`.
    have hab : Real.exp (-ε₀) - 1 ≤ Real.exp ε₀ - 1 := by
      linarith [Real.exp_le_exp.mpr (show -ε₀ ≤ ε₀ by linarith)]
    have hbdd_i : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))),
        ∀ᵐ y ∂μprod, g (y i) ∈ Set.Icc (Real.exp (-ε₀) - 1) (Real.exp ε₀ - 1) := by
      intro i _
      rw [ae_iff]
      have hmeas_zero :
          μprod {y : Fin (m + 1) → Fin B |
            ¬ g (y i) ∈ Set.Icc (Real.exp (-ε₀) - 1) (Real.exp ε₀ - 1)} = 0 := by
        have hsub :
            {y : Fin (m + 1) → Fin B |
              ¬ g (y i) ∈ Set.Icc (Real.exp (-ε₀) - 1) (Real.exp ε₀ - 1)} ⊆
              (Function.eval i) ⁻¹' {b : Fin B | R d b = 0} := by
          intro y hy
          simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hy ⊢
          by_contra hpb0
          exact hy (hg_bounds (y i) hpb0)
        refine measure_mono_null hsub ?_
        have hmp : MeasurePreserving (Function.eval i) μprod μ0 :=
          measurePreserving_eval (fun _ : Fin (m + 1) ↦ μ0) i
        rw [hmp.measure_preimage (MeasurableSet.of_discrete.nullMeasurableSet)]
        refine (measureReal_eq_zero_iff (μ := μ0)).mp ?_
        have hset_eq : ({b : Fin B | R d b = 0} : Set (Fin B)) =
            ↑(Finset.univ.filter fun b : Fin B ↦ R d b = 0) := by
          ext b; simp
        rw [hset_eq, IsProbDist.measureReal_toMeasure_toPMF_finset]
        exact Finset.sum_eq_zero fun b hb ↦ (Finset.mem_filter.mp hb).2
      exact hmeas_zero
    have hhoeff := hindep.rpow_integral_abs_rpow_sum_le_of_mem_Icc
      (s := Finset.univ) hab (fun _ _ ↦ (Measurable.of_discrete).aemeasurable)
      hbdd_i (fun i _ ↦ hmean_i i) (fun _ ↦ (1 / ((m + 1 : ℕ) : ℝ))) hα0
    have hnonneg_int :
        0 ≤ ∫ y : Fin (m + 1) → Fin B,
          |∑ i : Fin (m + 1), (1 / ((m + 1 : ℕ) : ℝ)) * g (y i)| ^ α ∂μprod :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) α
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg_int _) hhoeff hα0.le
    rw [← Real.rpow_mul hnonneg_int, one_div_mul_cancel hα0.ne', Real.rpow_one] at hpow
    have hfactor :
        ∫ y : Fin (m + 1) → Fin B,
          |((1 / ((m + 1 : ℕ) : ℝ)) * ∑ i : Fin (m + 1), g (y i))| ^ α ∂μprod =
        ∫ y : Fin (m + 1) → Fin B,
          |∑ i : Fin (m + 1), (1 / ((m + 1 : ℕ) : ℝ)) * g (y i)| ^ α ∂μprod := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [← Finset.mul_sum]
    rw [hfactor]
    refine hpow.trans_eq ?_
    have hG_pos : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hG1 : 2 * Real.Gamma (α / 2 + 1) = α * Real.Gamma (α / 2) := by
      rw [Real.Gamma_add_one (by positivity : α / 2 ≠ 0)]
      ring
    have hdiff : (Real.exp ε₀ - 1) - (Real.exp (-ε₀) - 1) =
        (Real.exp (2 * ε₀) - 1) / Real.exp ε₀ := by
      rw [Real.exp_neg, show 2 * ε₀ = ε₀ + ε₀ by ring, Real.exp_add]
      have hexp_ne : Real.exp ε₀ ≠ 0 := (Real.exp_pos ε₀).ne'
      field_simp [hexp_ne]
      ring
    have hsum_beta :
        Real.sqrt (∑ _i : Fin (m + 1), (1 / ((m + 1 : ℕ) : ℝ)) ^ 2) =
          1 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hsq : ((m + 1 : ℕ) : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) ^ 2 =
          (1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 := by
        rw [div_pow, one_pow, div_pow, one_pow, Real.sq_sqrt hm1_pos.le]
        field_simp [hm1_pos.ne']
      rw [hsq, Real.sqrt_sq (by positivity)]
    have hdiff_nonneg : 0 ≤ (Real.exp (2 * ε₀) - 1) / Real.exp ε₀ := by
      have : 1 ≤ Real.exp (2 * ε₀) := Real.one_le_exp (by positivity)
      positivity
    rw [hdiff, hsum_beta]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one, hG1]
    have hbase :
        (((Real.exp (2 * ε₀) - 1) / Real.exp ε₀ / Real.sqrt 2) ^ α) *
          ((1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ α) =
        ((Real.exp (2 * ε₀) - 1) ^ 2 /
          (2 * ((m + 1 : ℕ) : ℝ) * Real.exp (2 * ε₀))) ^ (α / 2) := by
      have hsq_eq :
          (((Real.exp (2 * ε₀) - 1) / Real.exp ε₀ / Real.sqrt 2) *
            (1 / Real.sqrt ((m + 1 : ℕ) : ℝ))) ^ 2 =
          (Real.exp (2 * ε₀) - 1) ^ 2 /
            (2 * ((m + 1 : ℕ) : ℝ) * Real.exp (2 * ε₀)) := by
        have hm1_nonneg : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
        rw [mul_pow, div_pow, div_pow, div_pow, one_pow,
          Real.sq_sqrt zero_le_two, Real.sq_sqrt hm1_nonneg,
          ← Real.exp_nat_mul]
        have h2e : (2 : ℕ) * ε₀ = 2 * ε₀ := by norm_num
        rw [h2e]
        ring
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      conv_lhs => rw [show α = 2 * (α / 2) by ring, Real.rpow_mul (by positivity),
        Real.rpow_two, hsq_eq]
    rw [mul_assoc, hbase]

/-- Ternary $|\chi|^\alpha$-divergence bound on constant-prefix neighboring datasets:
for any `m : ℕ` (representing dataset size `m + 1`), `0 ≤ ε₀`, `2 ≤ α`, `ε₀`-LDP discrete
Markov kernel `R`, and points `d, d', d'' : X`,
$$D_{|\chi|^\alpha}(\mathcal{M}_{\mathrm{sh}}(\mathcal{D}'_{m+1}),
\mathcal{M}_{\mathrm{sh}}(\mathcal{D}''_{m+1}) \Vert \mathcal{M}_{\mathrm{sh}}(\mathcal{D}_{m+1}))
\le \begin{cases}
4\frac{(e^{\varepsilon_0} - 1)^2}{(m + 1) e^{\varepsilon_0}} & \text{if } \alpha = 2, \\
\alpha \Gamma(\alpha / 2)
\left(\frac{2(e^{2\varepsilon_0} - 1)^2}{(m + 1) e^{2\varepsilon_0}}\right)^{\alpha / 2}
& \text{otherwise.}
\end{cases}$$ -/
theorem ternaryChiDiv_same_le {B : ℕ} (m : ℕ) {ε₀ α : ℝ} (hε₀ : 0 ≤ ε₀) (hα : 2 ≤ α)
    {R : X → Fin B → ℝ} (hR : IsDiscreteMarkovKernel R) (hLDP : isLocalDP R ε₀)
    (d d' d'' : X) :
    ternaryChiDiv α
      (shuffleMech R (specialDataset m d d'))
      (shuffleMech R (specialDataset m d d''))
      (shuffleMech R (specialDataset m d d)) ≤
    ENNReal.ofReal
      (if α = 2 then
        4 * (Real.exp ε₀ - 1) ^ 2 / (((m + 1 : ℕ) : ℝ) * Real.exp ε₀)
      else
        α * Real.Gamma (α / 2) *
          (2 * (Real.exp (2 * ε₀) - 1) ^ 2 / (((m + 1 : ℕ) : ℝ) * Real.exp (2 * ε₀))) ^
            (α / 2)) := by
  have hα1 : 1 ≤ α := by linarith
  have htri := ternaryChiDiv_le_sum_pearsons hα1
    ((isDiscreteMarkovKernel_shuffleMech hR) (specialDataset m d d))
    (P := shuffleMech R (specialDataset m d d'))
    (Q := shuffleMech R (specialDataset m d d''))
  have hb1 := pearsonVajda_same_le m hε₀ hα hR hLDP d d'
  have hb2 := pearsonVajda_same_le m hε₀ hα hR hLDP d d''
  refine htri.trans ?_
  split_ifs with hα2
  · simp only [hα2, ↓reduceIte] at hb1 hb2
    subst hα2
    calc
      ENNReal.ofReal ((2 : ℝ) ^ ((2 : ℝ) - 1)) *
          (ternaryChiDiv 2 (shuffleMech R (specialDataset m d d'))
            (shuffleMech R (specialDataset m d d)) (shuffleMech R (specialDataset m d d)) +
           ternaryChiDiv 2 (shuffleMech R (specialDataset m d d''))
            (shuffleMech R (specialDataset m d d)) (shuffleMech R (specialDataset m d d)))
        ≤ ENNReal.ofReal ((2 : ℝ) ^ ((2 : ℝ) - 1)) *
            (ENNReal.ofReal ((Real.exp ε₀ - 1) ^ 2 / (((m + 1 : ℕ) : ℝ) * Real.exp ε₀)) +
             ENNReal.ofReal ((Real.exp ε₀ - 1) ^ 2 / (((m + 1 : ℕ) : ℝ) * Real.exp ε₀))) :=
          mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) zero_le
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((2 : ℝ) - 1) *
            ((Real.exp ε₀ - 1) ^ 2 / (((m + 1 : ℕ) : ℝ) * Real.exp ε₀) +
             (Real.exp ε₀ - 1) ^ 2 / (((m + 1 : ℕ) : ℝ) * Real.exp ε₀))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (4 * (Real.exp ε₀ - 1) ^ 2 / (((m + 1 : ℕ) : ℝ) * Real.exp ε₀)) := by
          congr 1
          norm_num
          ring
  · simp only [hα2, ↓reduceIte] at hb1 hb2
    have hG : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (by positivity)
    have h2pow : (2 : ℝ) ^ (α - 1) * 2 = (4 : ℝ) ^ (α / 2) := by
      have h21 : (2 : ℝ) ^ (α - 1) * 2 = (2 : ℝ) ^ α := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        ring
      rw [h21, show α = 2 * (α / 2) by ring, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_two]
      norm_num
    have hnum_nonneg :
        0 ≤ (Real.exp (2 * ε₀) - 1) ^ 2 /
          (2 * ((m + 1 : ℕ) : ℝ) * Real.exp (2 * ε₀)) := by positivity
    have h4_nonneg : (0 : ℝ) ≤ 4 := by norm_num
    calc
      ENNReal.ofReal ((2 : ℝ) ^ (α - 1)) *
          (ternaryChiDiv α (shuffleMech R (specialDataset m d d'))
            (shuffleMech R (specialDataset m d d)) (shuffleMech R (specialDataset m d d)) +
           ternaryChiDiv α (shuffleMech R (specialDataset m d d''))
            (shuffleMech R (specialDataset m d d)) (shuffleMech R (specialDataset m d d)))
        ≤ ENNReal.ofReal ((2 : ℝ) ^ (α - 1)) *
            (ENNReal.ofReal
              (α * Real.Gamma (α / 2) *
                ((Real.exp (2 * ε₀) - 1) ^ 2 /
                  (2 * ((m + 1 : ℕ) : ℝ) * Real.exp (2 * ε₀))) ^ (α / 2)) +
             ENNReal.ofReal
              (α * Real.Gamma (α / 2) *
                ((Real.exp (2 * ε₀) - 1) ^ 2 /
                  (2 * ((m + 1 : ℕ) : ℝ) * Real.exp (2 * ε₀))) ^ (α / 2))) :=
          mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) zero_le
      _ = ENNReal.ofReal ((2 : ℝ) ^ (α - 1) *
            (α * Real.Gamma (α / 2) *
              ((Real.exp (2 * ε₀) - 1) ^ 2 /
                (2 * ((m + 1 : ℕ) : ℝ) * Real.exp (2 * ε₀))) ^ (α / 2) +
             α * Real.Gamma (α / 2) *
              ((Real.exp (2 * ε₀) - 1) ^ 2 /
                (2 * ((m + 1 : ℕ) : ℝ) * Real.exp (2 * ε₀))) ^ (α / 2))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal
            (α * Real.Gamma (α / 2) *
              (2 * (Real.exp (2 * ε₀) - 1) ^ 2 / (((m + 1 : ℕ) : ℝ) * Real.exp (2 * ε₀))) ^
                (α / 2)) := by
          congr 1
          calc
            (2 : ℝ) ^ (α - 1) *
                (α * Real.Gamma (α / 2) *
                  ((Real.exp (2 * ε₀) - 1) ^ 2 /
                    (2 * ((m + 1 : ℕ) : ℝ) * Real.exp (2 * ε₀))) ^ (α / 2) +
                 α * Real.Gamma (α / 2) *
                  ((Real.exp (2 * ε₀) - 1) ^ 2 /
                    (2 * ((m + 1 : ℕ) : ℝ) * Real.exp (2 * ε₀))) ^ (α / 2))
              = α * Real.Gamma (α / 2) *
                  (((2 : ℝ) ^ (α - 1) * 2) *
                    ((Real.exp (2 * ε₀) - 1) ^ 2 /
                      (2 * ((m + 1 : ℕ) : ℝ) * Real.exp (2 * ε₀))) ^ (α / 2)) := by ring
            _ = α * Real.Gamma (α / 2) *
                  ((4 : ℝ) ^ (α / 2) *
                    ((Real.exp (2 * ε₀) - 1) ^ 2 /
                      (2 * ((m + 1 : ℕ) : ℝ) * Real.exp (2 * ε₀))) ^ (α / 2)) := by
                  rw [h2pow]
            _ = α * Real.Gamma (α / 2) *
                  (4 * ((Real.exp (2 * ε₀) - 1) ^ 2 /
                    (2 * ((m + 1 : ℕ) : ℝ) * Real.exp (2 * ε₀)))) ^ (α / 2) := by
                  rw [← Real.mul_rpow h4_nonneg hnum_nonneg]
            _ = α * Real.Gamma (α / 2) *
                  (2 * (Real.exp (2 * ε₀) - 1) ^ 2 /
                    (((m + 1 : ℕ) : ℝ) * Real.exp (2 * ε₀))) ^ (α / 2) := by
                  congr 2
                  field_simp
                  ring

end SpecialCaseMoments

section ShuffleTernaryDP

/-- Effective sample size $\overline{k} = \lfloor \frac{k - 1}{2 e^{\varepsilon_0}} \rfloor + 1$. -/
noncomputable def kBar (k : ℕ) (ε₀ : ℝ) : ℕ :=
  Nat.floor (((k : ℝ) - 1) / (2 * Real.exp ε₀)) + 1

/-- Upper bound $\zeta(\alpha)^\alpha$ on the ternary $|\chi|^\alpha$-divergence of the
$k$-client shuffle mechanism: for $\alpha \ge 2$,
$$\begin{cases}
4 \frac{(e^{\varepsilon_0} - 1)^2}{\overline{k} e^{\varepsilon_0}}
  + (e^{\varepsilon_0} - e^{-\varepsilon_0})^\alpha e^{-\frac{k - 1}{8 e^{\varepsilon_0}}}
  & \text{if } \alpha = 2, \\
\alpha \Gamma(\alpha / 2)
  \left(\frac{2 (e^{2\varepsilon_0} - 1)^2}{\overline{k} e^{2\varepsilon_0}}\right)^{\alpha / 2}
  + (e^{\varepsilon_0} - e^{-\varepsilon_0})^\alpha e^{-\frac{k - 1}{8 e^{\varepsilon_0}}}
  & \text{otherwise,}
\end{cases}$$
extended by $(e^{\varepsilon_0} - e^{-\varepsilon_0})^\alpha$ on $1 \le \alpha < 2$. -/
noncomputable def shuffleTernaryBound (k : ℕ) (ε₀ α : ℝ) : ℝ :=
  if α < 2 then
    (Real.exp ε₀ - Real.exp (-ε₀)) ^ α
  else
    (if α = 2 then
      4 * (Real.exp ε₀ - 1) ^ 2 / ((kBar k ε₀ : ℝ) * Real.exp ε₀)
    else
      α * Real.Gamma (α / 2) *
        (2 * (Real.exp (2 * ε₀) - 1) ^ 2 / ((kBar k ε₀ : ℝ) * Real.exp (2 * ε₀))) ^ (α / 2)) +
    (Real.exp ε₀ - Real.exp (-ε₀)) ^ α * Real.exp (-(((k : ℝ) - 1) / (8 * Real.exp ε₀)))

/-- Unfolding formula for `shuffleTernaryBound`. -/
lemma shuffleTernaryBound_def (k : ℕ) (ε₀ α : ℝ) :
    shuffleTernaryBound k ε₀ α =
      if α < 2 then
        (Real.exp ε₀ - Real.exp (-ε₀)) ^ α
      else
        (if α = 2 then
          4 * (Real.exp ε₀ - 1) ^ 2 / ((kBar k ε₀ : ℝ) * Real.exp ε₀)
        else
          α * Real.Gamma (α / 2) *
            (2 * (Real.exp (2 * ε₀) - 1) ^ 2 / ((kBar k ε₀ : ℝ) * Real.exp (2 * ε₀))) ^
              (α / 2)) +
        (Real.exp ε₀ - Real.exp (-ε₀)) ^ α * Real.exp (-(((k : ℝ) - 1) / (8 * Real.exp ε₀))) :=
  rfl

lemma shuffleTernaryBound_nonneg (k : ℕ) {ε₀ α : ℝ} (hε₀ : 0 ≤ ε₀) (hα : 1 ≤ α) :
    0 ≤ shuffleTernaryBound k ε₀ α := by
  have hkBar : (0 : ℝ) < (kBar k ε₀ : ℝ) := by
    have : 1 ≤ kBar k ε₀ := Nat.le_add_left 1 _
    positivity
  have hG : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hexp_diff : 0 ≤ Real.exp ε₀ - Real.exp (-ε₀) := by
    linarith [Real.exp_le_exp.mpr (show -ε₀ ≤ ε₀ by linarith)]
  unfold shuffleTernaryBound
  split_ifs
  · exact Real.rpow_nonneg hexp_diff α
  · refine add_nonneg ?_ (mul_nonneg (Real.rpow_nonneg hexp_diff α) (Real.exp_pos _).le)
    positivity
  · refine add_nonneg ?_ (mul_nonneg (Real.rpow_nonneg hexp_diff α) (Real.exp_pos _).le)
    positivity

/-- Base-case ($m = 0$, i.e. single-client) bound
$E_0 \le (e^{\varepsilon_0} - e^{-\varepsilon_0})^\alpha$. -/
private lemma ternaryChiDiv_special_zero_le {B : ℕ} {ε₀ α : ℝ} (hε₀ : 0 ≤ ε₀) (hα : 1 ≤ α)
    {R : X → Fin B → ℝ} (hR : IsDiscreteMarkovKernel R) (hLDP : isLocalDP R ε₀)
    (d d' d'' : X) :
    ternaryChiDiv α
      (shuffleMech R (specialDataset 0 d'' d))
      (shuffleMech R (specialDataset 0 d'' d'))
      (shuffleMech R (specialDataset 0 d'' d'')) ≤
    ENNReal.ofReal ((Real.exp ε₀ - Real.exp (-ε₀)) ^ α) := by
  classical
  have hα0 : 0 < α := by linarith
  have hexp_diff : 0 ≤ Real.exp ε₀ - Real.exp (-ε₀) := by
    linarith [Real.exp_le_exp.mpr (show -ε₀ ≤ ε₀ by linarith)]
  have h0_imp : ∀ h : histogramSet B 1,
      shuffleMech R (specialDataset 0 d'' d'') h = 0 →
      shuffleMech R (specialDataset 0 d'' d) h = 0 ∧
      shuffleMech R (specialDataset 0 d'' d') h = 0 := fun h h0 ↦
    ⟨shuffleMech_special_zero_imp hR hLDP d'' d h0,
     shuffleMech_special_zero_imp hR hLDP d'' d' h0⟩
  rw [ternaryChiDiv_def]
  have hterm_le : ∀ h : histogramSet B 1,
      (if shuffleMech R (specialDataset 0 d'' d'') h = 0 then
        if shuffleMech R (specialDataset 0 d'' d) h =
           shuffleMech R (specialDataset 0 d'' d') h then 0 else ⊤
      else ENNReal.ofReal
        (|shuffleMech R (specialDataset 0 d'' d) h -
            shuffleMech R (specialDataset 0 d'' d') h| ^ α /
          shuffleMech R (specialDataset 0 d'' d'') h ^ (α - 1))) ≤
      ENNReal.ofReal
        (shuffleMech R (specialDataset 0 d'' d'') h * (Real.exp ε₀ - Real.exp (-ε₀)) ^ α) := by
    intro h
    by_cases h0 : shuffleMech R (specialDataset 0 d'' d'') h = 0
    · obtain ⟨h1, h2⟩ := h0_imp h h0
      simp [h0, h1, h2]
    · have hpos : 0 < shuffleMech R (specialDataset 0 d'' d'') h :=
        lt_of_le_of_ne ((isDiscreteMarkovKernel_shuffleMech hR).nonneg _ h) (Ne.symm h0)
      simp only [h0, ↓reduceIte]
      refine ENNReal.ofReal_le_ofReal ?_
      have h0_fin1 : (0 : Fin 1) = Fin.last 0 := rfl
      have hle_hi1 : shuffleMech R (specialDataset 0 d'' d) h ≤
          Real.exp ε₀ * shuffleMech R (specialDataset 0 d'' d'') h := by
        simp only [shuffleMech_eq_prodShuffleDist, prodShuffleDist_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        rw [Fin.prod_univ_one, Fin.prod_univ_one, h0_fin1]
        simp only [specialDataset_def, Fin.lastCases_last]
        exact isLocalDP_pointwise hLDP d d'' (y (Fin.last 0))
      have hle_lo1 : Real.exp (-ε₀) * shuffleMech R (specialDataset 0 d'' d'') h ≤
          shuffleMech R (specialDataset 0 d'' d) h := by
        have h1 : shuffleMech R (specialDataset 0 d'' d'') h ≤
            Real.exp ε₀ * shuffleMech R (specialDataset 0 d'' d) h := by
          simp only [shuffleMech_eq_prodShuffleDist, prodShuffleDist_def, Finset.mul_sum]
          refine Finset.sum_le_sum fun y _ ↦ ?_
          rw [Fin.prod_univ_one, Fin.prod_univ_one, h0_fin1]
          simp only [specialDataset_def, Fin.lastCases_last]
          exact isLocalDP_pointwise hLDP d'' d (y (Fin.last 0))
        rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos ε₀)]
        linarith
      have hle_hi2 : shuffleMech R (specialDataset 0 d'' d') h ≤
          Real.exp ε₀ * shuffleMech R (specialDataset 0 d'' d'') h := by
        simp only [shuffleMech_eq_prodShuffleDist, prodShuffleDist_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        rw [Fin.prod_univ_one, Fin.prod_univ_one, h0_fin1]
        simp only [specialDataset_def, Fin.lastCases_last]
        exact isLocalDP_pointwise hLDP d' d'' (y (Fin.last 0))
      have hle_lo2 : Real.exp (-ε₀) * shuffleMech R (specialDataset 0 d'' d'') h ≤
          shuffleMech R (specialDataset 0 d'' d') h := by
        have h1 : shuffleMech R (specialDataset 0 d'' d'') h ≤
            Real.exp ε₀ * shuffleMech R (specialDataset 0 d'' d') h := by
          simp only [shuffleMech_eq_prodShuffleDist, prodShuffleDist_def, Finset.mul_sum]
          refine Finset.sum_le_sum fun y _ ↦ ?_
          rw [Fin.prod_univ_one, Fin.prod_univ_one, h0_fin1]
          simp only [specialDataset_def, Fin.lastCases_last]
          exact isLocalDP_pointwise hLDP d'' d' (y (Fin.last 0))
        rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos ε₀)]
        linarith
      have habs :
          |shuffleMech R (specialDataset 0 d'' d) h -
            shuffleMech R (specialDataset 0 d'' d') h| ≤
          (Real.exp ε₀ - Real.exp (-ε₀)) * shuffleMech R (specialDataset 0 d'' d'') h := by
        rw [abs_le]
        constructor <;> nlinarith
      calc
        |shuffleMech R (specialDataset 0 d'' d) h -
            shuffleMech R (specialDataset 0 d'' d') h| ^ α /
          shuffleMech R (specialDataset 0 d'' d'') h ^ (α - 1)
          ≤ ((Real.exp ε₀ - Real.exp (-ε₀)) *
              shuffleMech R (specialDataset 0 d'' d'') h) ^ α /
            shuffleMech R (specialDataset 0 d'' d'') h ^ (α - 1) :=
            div_le_div_of_nonneg_right
              (Real.rpow_le_rpow (abs_nonneg _) habs hα0.le)
              (Real.rpow_pos_of_pos hpos _).le
        _ = (Real.exp ε₀ - Real.exp (-ε₀)) ^ α *
              (shuffleMech R (specialDataset 0 d'' d'') h ^ α /
               shuffleMech R (specialDataset 0 d'' d'') h ^ (α - 1)) := by
            rw [Real.mul_rpow hexp_diff hpos.le, mul_div_assoc]
        _ = shuffleMech R (specialDataset 0 d'' d'') h *
              (Real.exp ε₀ - Real.exp (-ε₀)) ^ α := by
            rw [Real.rpow_sub hpos, Real.rpow_one]
            have hrpow_pos : 0 < shuffleMech R (specialDataset 0 d'' d'') h ^ α :=
              Real.rpow_pos_of_pos hpos α
            field_simp [hpos.ne', hrpow_pos.ne']
  calc
    (∑ h : histogramSet B 1, _)
      ≤ ∑ h : histogramSet B 1,
          ENNReal.ofReal
            (shuffleMech R (specialDataset 0 d'' d'') h * (Real.exp ε₀ - Real.exp (-ε₀)) ^ α) :=
        Finset.sum_le_sum fun h _ ↦ hterm_le h
    _ = ENNReal.ofReal
          (∑ h : histogramSet B 1,
            shuffleMech R (specialDataset 0 d'' d'') h * (Real.exp ε₀ - Real.exp (-ε₀)) ^ α) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun h _ ↦
          mul_nonneg ((isDiscreteMarkovKernel_shuffleMech hR).nonneg _ h)
            (Real.rpow_nonneg hexp_diff α)]
    _ = ENNReal.ofReal ((Real.exp ε₀ - Real.exp (-ε₀)) ^ α) := by
        rw [← Finset.sum_mul, (isDiscreteMarkovKernel_shuffleMech hR).sum_eq_one _, one_mul]

/-- Ternary $|\chi|^\alpha$-divergence bound for the $k$-client shuffle mechanism:
for any `1 ≤ k`, `0 ≤ ε₀`, `1 ≤ α` (with the sharp piecewise formula for `2 ≤ α`),
`ε₀`-LDP discrete Markov kernel `R`, and mutually adjacent triple `D, D', D'' : Fin k → X`,
$$D_{|\chi|^\alpha}(\mathcal{M}_{\mathrm{sh}}(\mathcal{D}), \mathcal{M}_{\mathrm{sh}}(\mathcal{D}')
  \Vert \mathcal{M}_{\mathrm{sh}}(\mathcal{D}''))
  \le \mathrm{shuffleTernaryBound}(k, \varepsilon_0, \alpha).$$ -/
theorem ternaryChiDiv_shuffleMech_le {B k : ℕ} (hk : 1 ≤ k) {ε₀ α : ℝ}
    (hε₀ : 0 ≤ ε₀) (hα : 1 ≤ α) {R : X → Fin B → ℝ}
    (hR : IsDiscreteMarkovKernel R) (hLDP : isLocalDP R ε₀)
    {D D' D'' : Fin k → X} (hAdj : MutuallyAdjacentTriple D D' D'') :
    ternaryChiDiv α (shuffleMech R D) (shuffleMech R D') (shuffleMech R D'') ≤
      ENNReal.ofReal (shuffleTernaryBound k ε₀ α) := by
  classical
  -- Step 1: Extract the single differing coordinate `i₀ : Fin k`.
  obtain ⟨i₀, hi₀⟩ := mutuallyAdjacentTriple_iff.mp hAdj
  let d := D i₀
  let d' := D' i₀
  let d'' := D'' i₀
  -- Step 2: Apply the binomial reduction (`thm:reduce_special_case`).
  have hred := ternaryChiDiv_shuffleMech_le_binomial hk hε₀ hα hR hLDP hi₀
  let q : ℝ := Real.exp (-ε₀)
  have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  let qI : unitInterval := ⟨q, hq_mem⟩
  let E : ℕ → ℝ := fun m ↦
    (ternaryChiDiv α
      (shuffleMech R (specialDataset m d'' d))
      (shuffleMech R (specialDataset m d'' d'))
      (shuffleMech R (specialDataset m d'' d''))).toReal
  have hE_fin : ∀ m : ℕ,
      ternaryChiDiv α
        (shuffleMech R (specialDataset m d'' d))
        (shuffleMech R (specialDataset m d'' d'))
        (shuffleMech R (specialDataset m d'' d'')) ≠ ⊤ := fun m ↦
    ternaryChiDiv_ne_top α (fun h h0 ↦
      (shuffleMech_special_zero_imp hR hLDP d'' d h0).trans
        (shuffleMech_special_zero_imp hR hLDP d'' d' h0).symm)
  have hexp_diff : 0 ≤ Real.exp ε₀ - Real.exp (-ε₀) := by
    linarith [Real.exp_le_exp.mpr (show -ε₀ ≤ ε₀ by linarith)]
  have hE0_le : E 0 ≤ (Real.exp ε₀ - Real.exp (-ε₀)) ^ α := by
    have h0 := ternaryChiDiv_special_zero_le hε₀ hα hR hLDP d d' d''
    exact ((ENNReal.toReal_le_toReal (hE_fin 0) ENNReal.ofReal_ne_top).mpr h0).trans_eq
      (ENNReal.toReal_ofReal (Real.rpow_nonneg hexp_diff α))
  have hE_mono : ∀ m : ℕ, E m ≤ E 0 := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      exact ((ENNReal.toReal_le_toReal (hE_fin (m + 1)) (hE_fin m)).mpr
        (ternaryChiDiv_special_antitone m hα hR d'' d d' d'')).trans ih
  let binW : ℕ → ℝ := fun m ↦
    ((k - 1).choose m : ℝ) * q ^ m * (1 - q) ^ (k - 1 - m)
  have hbinW_nn : ∀ m : ℕ, 0 ≤ binW m := fun m ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq_mem.1 m))
      (pow_nonneg (sub_nonneg.mpr hq_mem.2) _)
  have hbinW_sum : ∑ m ∈ Finset.range k, binW m = 1 := by
    have hk1 : k = (k - 1) + 1 := by omega
    rw [hk1]
    calc
      ∑ m ∈ Finset.range (k - 1 + 1), binW m
        = ∑ m ∈ Finset.range (k - 1 + 1),
            q ^ m * (1 - q) ^ (k - 1 - m) * ((k - 1).choose m : ℝ) :=
          Finset.sum_congr rfl fun m _ ↦ by dsimp only [binW]; ring
      _ = (q + (1 - q)) ^ (k - 1) := (add_pow q (1 - q) (k - 1)).symm
      _ = 1 := by rw [add_sub_cancel, one_pow]
  have hred_real :
      ternaryChiDiv α (shuffleMech R D) (shuffleMech R D') (shuffleMech R D'') ≤
        ENNReal.ofReal (∑ m ∈ Finset.range k, binW m * E m) := by
    refine hred.trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦ mul_nonneg (hbinW_nn m) ENNReal.toReal_nonneg]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [ENNReal.ofReal_mul (hbinW_nn m), ENNReal.ofReal_toReal (hE_fin m)]
  by_cases hα_lt2 : α < 2
  · unfold shuffleTernaryBound
    simp only [hα_lt2, ↓reduceIte]
    refine hred_real.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      (∑ m ∈ Finset.range k, binW m * E m)
        ≤ ∑ m ∈ Finset.range k, binW m * (Real.exp ε₀ - Real.exp (-ε₀)) ^ α :=
          Finset.sum_le_sum fun m _ ↦
            mul_le_mul_of_nonneg_left ((hE_mono m).trans hE0_le) (hbinW_nn m)
      _ = (∑ m ∈ Finset.range k, binW m) * (Real.exp ε₀ - Real.exp (-ε₀)) ^ α :=
          (Finset.sum_mul _ _ _).symm
      _ = (Real.exp ε₀ - Real.exp (-ε₀)) ^ α := by rw [hbinW_sum, one_mul]
  · have hα2 : 2 ≤ α := not_lt.mp hα_lt2
    -- Step 3: Split the binomial sum at `m₀ = ⌊(1/2) * (q * (k - 1))⌋`.
    let μ_mean : ℝ := q * ((k - 1 : ℕ) : ℝ)
    let m₀ : ℕ := Nat.floor ((1 / 2 : ℝ) * μ_mean)
    have hsplit :
        (∑ m ∈ Finset.range k, binW m * E m) =
        (∑ m ∈ (Finset.range k).filter (fun m ↦ m < m₀), binW m * E m) +
        (∑ m ∈ (Finset.range k).filter (fun m ↦ ¬ m < m₀), binW m * E m) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have htail_prob :
        (∑ m ∈ (Finset.range k).filter (fun m ↦ m < m₀), binW m) ≤
        Real.exp (-(((k : ℝ) - 1) / (8 * Real.exp ε₀))) := by
      have hsub :
          ((Finset.range k).filter (fun m ↦ m < m₀) : Set ℕ) ⊆
            {m : ℕ | (m : ℝ) < (1 - (1 / 2 : ℝ)) * ((qI : ℝ) * ((k - 1 : ℕ) : ℝ))} := by
        intro m hm
        rw [Finset.mem_coe, Finset.mem_filter] at hm
        rw [Set.mem_ofPred_eq]
        have hm_succ : (m : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast hm.2
        have hm0_le : (m₀ : ℝ) ≤ (1 / 2 : ℝ) * μ_mean := Nat.floor_le (by positivity)
        have hhalf : (1 - (1 / 2 : ℝ)) * ((qI : ℝ) * ((k - 1 : ℕ) : ℝ)) =
            (1 / 2 : ℝ) * μ_mean := by
          dsimp only [μ_mean, qI]
          ring
        linarith
      have hchernoff := ProbabilityTheory.binomial_real_lt_one_sub_mul_le_exp
        (k - 1) qI (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hbin_sum :
          (∑ m ∈ (Finset.range k).filter (fun m ↦ m < m₀), binW m) ≤
          (Bin(k - 1, qI)).real
            {m : ℕ | (m : ℝ) < (1 - (1 / 2 : ℝ)) * ((qI : ℝ) * ((k - 1 : ℕ) : ℝ))} := by
        have hmeas_sum :
            (Bin(k - 1, qI)).real ↑((Finset.range k).filter (fun m ↦ m < m₀)) =
              ∑ m ∈ (Finset.range k).filter (fun m ↦ m < m₀), binW m := by
          have hunion :
              (((Finset.range k).filter (fun m ↦ m < m₀) : Finset ℕ) : Set ℕ) =
                ⋃ m ∈ (Finset.range k).filter (fun m ↦ m < m₀), ({m} : Set ℕ) := by
            ext x; simp
          rw [hunion, MeasureTheory.measureReal_biUnion_finset
            (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij)
            (fun _ _ ↦ measurableSet_singleton _)]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [ProbabilityTheory.binomial_real_singleton]
        rw [← hmeas_sum]
        exact measureReal_mono hsub
      refine hbin_sum.trans (hchernoff.trans_eq ?_)
      congr 1
      have hk_cast : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
      simp only [qI, q, hk_cast, Real.exp_neg]
      have hexp_ne : Real.exp ε₀ ≠ 0 := (Real.exp_pos ε₀).ne'
      field_simp [hexp_ne]
      ring
    have hlower_sum :
        (∑ m ∈ (Finset.range k).filter (fun m ↦ m < m₀), binW m * E m) ≤
        (Real.exp ε₀ - Real.exp (-ε₀)) ^ α * Real.exp (-(((k : ℝ) - 1) / (8 * Real.exp ε₀))) := by
      calc
        (∑ m ∈ (Finset.range k).filter (fun m ↦ m < m₀), binW m * E m)
          ≤ ∑ m ∈ (Finset.range k).filter (fun m ↦ m < m₀),
              binW m * (Real.exp ε₀ - Real.exp (-ε₀)) ^ α :=
            Finset.sum_le_sum fun m _ ↦
              mul_le_mul_of_nonneg_left ((hE_mono m).trans hE0_le) (hbinW_nn m)
        _ = (∑ m ∈ (Finset.range k).filter (fun m ↦ m < m₀), binW m) *
            (Real.exp ε₀ - Real.exp (-ε₀)) ^ α := (Finset.sum_mul _ _ _).symm
        _ ≤ Real.exp (-(((k : ℝ) - 1) / (8 * Real.exp ε₀))) *
              (Real.exp ε₀ - Real.exp (-ε₀)) ^ α :=
            mul_le_mul_of_nonneg_right htail_prob (Real.rpow_nonneg hexp_diff α)
        _ = (Real.exp ε₀ - Real.exp (-ε₀)) ^ α *
              Real.exp (-(((k : ℝ) - 1) / (8 * Real.exp ε₀))) := mul_comm _ _
    let mainTerm : ℝ :=
      if α = 2 then
        4 * (Real.exp ε₀ - 1) ^ 2 / ((kBar k ε₀ : ℝ) * Real.exp ε₀)
      else
        α * Real.Gamma (α / 2) *
          (2 * (Real.exp (2 * ε₀) - 1) ^ 2 / ((kBar k ε₀ : ℝ) * Real.exp (2 * ε₀))) ^ (α / 2)
    have hmain_nonneg : 0 ≤ mainTerm := by
      have hkBar : (0 : ℝ) < (kBar k ε₀ : ℝ) := by
        have : 1 ≤ kBar k ε₀ := Nat.le_add_left 1 _
        positivity
      have hG : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (by positivity)
      dsimp only [mainTerm]
      split_ifs <;> positivity
    have hm0_add_one : m₀ + 1 = kBar k ε₀ := by
      dsimp only [m₀, kBar, μ_mean, q]
      congr 2
      have hk_cast : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
      rw [hk_cast, Real.exp_neg]
      ring
    have hE_upper_le : ∀ m : ℕ, ¬ m < m₀ → E m ≤ mainTerm := by
      intro m hnm
      have hm_ge : kBar k ε₀ ≤ m + 1 := by omega
      have hm_ge_real : (kBar k ε₀ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm_ge
      have hkBar_pos : (0 : ℝ) < (kBar k ε₀ : ℝ) := by
        have : 1 ≤ kBar k ε₀ := Nat.le_add_left 1 _
        positivity
      have hspec := ternaryChiDiv_same_le m hε₀ hα2 hR hLDP d'' d d'
      have hEm_le :
          E m ≤
            (if α = 2 then
              4 * (Real.exp ε₀ - 1) ^ 2 / (((m + 1 : ℕ) : ℝ) * Real.exp ε₀)
            else
              α * Real.Gamma (α / 2) *
                (2 * (Real.exp (2 * ε₀) - 1) ^ 2 /
                  (((m + 1 : ℕ) : ℝ) * Real.exp (2 * ε₀))) ^ (α / 2)) := by
        exact ((ENNReal.toReal_le_toReal (hE_fin m) ENNReal.ofReal_ne_top).mpr hspec).trans_eq
          (ENNReal.toReal_ofReal (by split_ifs <;> positivity))
      refine hEm_le.trans ?_
      dsimp only [mainTerm]
      split_ifs with hα_eq2
      · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right hm_ge_real (Real.exp_pos ε₀).le)
      · have hG : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right hm_ge_real (Real.exp_pos (2 * ε₀)).le)
    have hupper_sum :
        (∑ m ∈ (Finset.range k).filter (fun m ↦ ¬ m < m₀), binW m * E m) ≤ mainTerm := by
      calc
        (∑ m ∈ (Finset.range k).filter (fun m ↦ ¬ m < m₀), binW m * E m)
          ≤ ∑ m ∈ (Finset.range k).filter (fun m ↦ ¬ m < m₀), binW m * mainTerm :=
            Finset.sum_le_sum fun m hm ↦
              mul_le_mul_of_nonneg_left (hE_upper_le m (Finset.mem_filter.mp hm).2) (hbinW_nn m)
        _ = (∑ m ∈ (Finset.range k).filter (fun m ↦ ¬ m < m₀), binW m) * mainTerm :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ m ∈ Finset.range k, binW m) * mainTerm := by
            refine mul_le_mul_of_nonneg_right ?_ hmain_nonneg
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun m _ _ ↦ hbinW_nn m
        _ = 1 * mainTerm := by rw [hbinW_sum]
        _ = mainTerm := one_mul mainTerm
    refine hred_real.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hsplit]
    unfold shuffleTernaryBound
    simp only [hα_lt2, ↓reduceIte]
    dsimp only [mainTerm] at hupper_sum
    linarith

/-- For any `1 ≤ k`, `0 ≤ ε₀`, and `ε₀`-LDP discrete Markov kernel `R`, the $k$-client shuffle
mechanism `shuffleMech R` satisfies $\zeta$-ternary $|\chi|^\alpha$-DP with
$\zeta(\alpha) = \mathrm{shuffleTernaryBound}(k, \varepsilon_0, \alpha)^{1 / \alpha}$. -/
theorem isTernaryChiDP_shuffleMech {B k : ℕ} (hk : 1 ≤ k) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    {R : X → Fin B → ℝ} (hR : IsDiscreteMarkovKernel R) (hLDP : isLocalDP R ε₀) :
    isTernaryChiDP (shuffleMech (k := k) R)
      (fun α ↦ (shuffleTernaryBound k ε₀ α) ^ (1 / α)) := by
  intro α hα
  have hα0 : 0 < α := by linarith
  have hb_nonneg : 0 ≤ shuffleTernaryBound k ε₀ α := shuffleTernaryBound_nonneg k hε₀ hα
  refine ⟨Real.rpow_nonneg hb_nonneg _, fun D D' D'' hAdj ↦ ?_⟩
  have hpow :
      ((shuffleTernaryBound k ε₀ α) ^ (1 / α)) ^ α = shuffleTernaryBound k ε₀ α := by
    rw [← Real.rpow_mul hb_nonneg, one_div_mul_cancel hα0.ne', Real.rpow_one]
  rw [hpow]
  exact ternaryChiDiv_shuffleMech_le hk hε₀ hα hR hLDP hAdj

end ShuffleTernaryDP

end Papers.arxiv_2107_08763
