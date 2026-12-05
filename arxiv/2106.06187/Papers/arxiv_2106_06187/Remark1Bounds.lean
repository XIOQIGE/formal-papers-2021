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

public import Papers.arxiv_2106_06187.SerAnalysis

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict SIC Error-Propagation Lower Bounds for Cell-Center Users (Remark 1)

This module formalizes the strict lower-bound inequalities in **Remark 1** (Section III.3,
lines 336–347) of Uday, Kumar, and Natarajan (`arXiv:2106.06187v1`), showing that under
two-stage successive interference cancellation (SIC) decoding of $U_2$, the operational symbol
error rates of $U_1$ and $U_3$ strictly exceed their genie-aided zero-error-propagation PAM
lower bounds for every noise level $\sigma_w > 0$.

## Main declarations

- `Papers.arxiv_2106_06187.remark1_ser_u1_sic_gt`: strict lower bound
  $P_{SER_1} > 2(1 - 2^{-\eta_1})
  Q\left(\frac{|\widetilde{P_{1,1}^2} - \widetilde{P_{1,1}^1}| h_{11}}{2\sigma_1}\right)$.
- `Papers.arxiv_2106_06187.remark1_ser_u3_sic_gt`: strict lower bound
  $P_{SER_3} > 2(1 - 2^{-\eta_3})
  Q\left(\frac{|\widetilde{P_{2,3}^2} - \widetilde{P_{2,3}^1}| h_{32}}{2\sigma_3}\right)$.

## Source correspondence

- `bare_jrnl_comsoc.tex` (Section III.3, Remark 1, lines 336–347).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace Papers.arxiv_2106_06187

/-- Helper: $\mathbb{P}(n \in (a, b))$ as an interval integral of the Gaussian PDF. -/
private theorem gaussianReal_real_Ioo_eq_intervalIntegral {σ : ℝ} (hσ : 0 < σ) {a b : ℝ}
    (hab : a ≤ b) :
    (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Ioo a b) =
      ∫ x in a..b, ProbabilityTheory.gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h ↦ ne_of_gt (sq_pos_of_pos hσ) (congrArg Subtype.val h)
  by_cases hlt : a < b
  · have hsub : Set.Ioc a b = Set.Ioo a b ∪ ({b} : Set ℝ) := by
      ext x
      simp only [Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hax, hxb⟩
        rcases lt_or_eq_of_le hxb with hlt' | rfl
        · exact Or.inl ⟨hax, hlt'⟩
        · exact Or.inr rfl
      · rintro (⟨hax, hxb⟩ | rfl)
        · exact ⟨hax, hxb.le⟩
        · exact ⟨hlt, le_rfl⟩
    have hmeas_eq : (ProbabilityTheory.gaussianReal 0 v).real (Set.Ioc a b) =
        (ProbabilityTheory.gaussianReal 0 v).real (Set.Ioo a b) :=
      gaussianReal_real_eq_of_union_finite hv hsub (Set.finite_singleton b)
    rw [← hmeas_eq, measureReal_def,
      ProbabilityTheory.gaussianReal_apply_eq_integral 0 hv (Set.Ioc a b),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
        ProbabilityTheory.gaussianPDFReal_nonneg 0 v _),
      ← intervalIntegral.integral_of_le hab]
  · have heq : a = b := le_antisymm hab (le_of_not_gt hlt)
    subst heq
    simp

/-- Helper: symmetry $\mathbb{P}(n \in (-b, -a)) = \mathbb{P}(n \in (a, b))$ for centered
Gaussian laws. -/
private theorem gaussianReal_real_Ioo_neg {σ : ℝ} (a b : ℝ) :
    (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Ioo (-b) (-a)) =
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Ioo a b) := by
  let μ := ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
  have hmap : μ.map (fun x : ℝ ↦ -x) = μ := by
    simpa [μ] using
      ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := ⟨σ ^ 2, sq_nonneg σ⟩)
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioo a b = Set.Ioo (-b) (-a) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith
  rw [← hpre, measureReal_def,
    ← Measure.map_apply (measurable_neg : Measurable fun x : ℝ ↦ -x) measurableSet_Ioo,
    hmap, ← measureReal_def]

/-- Helper: $\mathbb{P}_{\mathcal{N}(0, \sigma^2)}((a, b)) > (M_1 - 1)
\mathbb{P}_{\mathcal{N}(0, \sigma^2)}((c, e))$ whenever $0 < a < b$, $b - a = (M_1 - 1)(e - c) > 0$,
$a < c$, and $b < e$. -/
private theorem gaussianReal_Ioo_gt_mul_of_affine {σ : ℝ} (hσ : 0 < σ) {M₁ : ℕ}
    {a b c e : ℝ} (ha : 0 < a) (hab : a < b) (hce : c < e)
    (hlen : b - a = ((M₁ - 1 : ℕ) : ℝ) * (e - c)) (hac : a < c) (hbe : b < e) :
    ((M₁ - 1 : ℕ) : ℝ) *
        (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Ioo c e) <
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Ioo a b) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let L₁ : ℝ := b - a
  let L₂ : ℝ := e - c
  have hL₁ : 0 < L₁ := sub_pos.mpr hab
  have hL₂ : 0 < L₂ := sub_pos.mpr hce
  let k : ℝ := ((M₁ - 1 : ℕ) : ℝ)
  have hL_eq : L₁ = k * L₂ := hlen
  let g : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 v
  have hI₁ : (ProbabilityTheory.gaussianReal 0 v).real (Set.Ioo a b) =
      L₁ * ∫ t in (0 : ℝ)..1, g (a + L₁ * t) := by
    rw [gaussianReal_real_Ioo_eq_intervalIntegral hσ hab.le]
    have hcomp := intervalIntegral.smul_integral_comp_add_mul (f := g) L₁ a (a := 0) (b := 1)
    rw [mul_zero, add_zero, mul_one, show a + L₁ = b by dsimp only [L₁]; ring,
      smul_eq_mul] at hcomp
    exact hcomp.symm
  have hI₂ : k * (ProbabilityTheory.gaussianReal 0 v).real (Set.Ioo c e) =
      L₁ * ∫ t in (0 : ℝ)..1, g (c + L₂ * t) := by
    rw [gaussianReal_real_Ioo_eq_intervalIntegral hσ hce.le]
    have hcomp := intervalIntegral.smul_integral_comp_add_mul (f := g) L₂ c (a := 0) (b := 1)
    rw [mul_zero, add_zero, mul_one, show c + L₂ = e by dsimp only [L₂]; ring,
      smul_eq_mul] at hcomp
    change k * ∫ x in c..e, g x = _
    rw [← hcomp, ← mul_assoc, ← hL_eq]
  change k * (ProbabilityTheory.gaussianReal 0 v).real (Set.Ioo c e) <
    (ProbabilityTheory.gaussianReal 0 v).real (Set.Ioo a b)
  rw [hI₁, hI₂]
  refine mul_lt_mul_of_pos_left ?_ hL₁
  have hg_cont : Continuous g := by
    dsimp only [g]
    rw [ProbabilityTheory.gaussianPDFReal_def]
    fun_prop
  have hcont_left : ContinuousOn (fun t : ℝ ↦ g (c + L₂ * t)) (Set.Icc 0 1) :=
    (hg_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
  have hcont_right : ContinuousOn (fun t : ℝ ↦ g (a + L₁ * t)) (Set.Icc 0 1) :=
    (hg_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, g (c + L₂ * t) < g (a + L₁ * t) := by
    intro t ht
    simp only [Set.mem_Icc] at ht
    have hxt_pos : 0 < a + L₁ * t := by nlinarith only [ha, hL₁, ht.1]
    have hlt_xy : a + L₁ * t < c + L₂ * t := by
      have hdiff_eq : (c + L₂ * t) - (a + L₁ * t) = (1 - t) * (c - a) + t * (e - b) := by
        dsimp only [L₁, L₂]; ring
      have h0 : 0 ≤ (1 - t) * (c - a) :=
        mul_nonneg (by linarith only [ht.2]) (by linarith only [hac])
      have hpos_sum : 0 < (1 - t) * (c - a) + t * (e - b) := by
        rcases eq_or_lt_of_le ht.1 with h0eq | ht_pos
        · rw [← h0eq]; linarith only [hac]
        · exact add_pos_of_nonneg_of_pos h0 (mul_pos ht_pos (by linarith only [hbe]))
      linarith only [hdiff_eq, hpos_sum]
    have hsq : (a + L₁ * t) ^ 2 < (c + L₂ * t) ^ 2 := by nlinarith only [hxt_pos, hlt_xy]
    have hv_pos : (0 : ℝ) < v := sq_pos_of_pos hσ
    have hc_pos : 0 < (Real.sqrt (2 * Real.pi * v))⁻¹ := by positivity
    have hexp : Real.exp (-(c + L₂ * t - 0) ^ 2 / (2 * v)) <
        Real.exp (-(a + L₁ * t - 0) ^ 2 / (2 * v)) := by
      rw [Real.exp_lt_exp]
      simp only [sub_zero]
      exact div_lt_div_of_pos_right (neg_lt_neg hsq) (by positivity)
    dsimp only [g]
    rw [ProbabilityTheory.gaussianPDFReal_def]
    exact mul_lt_mul_of_pos_left hexp hc_pos
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    hcont_left hcont_right (fun t ht ↦ (hpt t ⟨ht.1.le, ht.2⟩).le)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hpt (1 / 2) ⟨by norm_num, by norm_num⟩⟩

/-- Helper: indicator arithmetic identity on four strictly ordered endpoints $P < Q < S$ and
$P < R < S$, away from $\{Q, R\}$. -/
private lemma indicator_Ioo_swap {P Q R S n : ℝ} (hPQ : P < Q) (hQS : Q < S)
    (hPR : P < R) (hRS : R < S) (hnQ : n ≠ Q) (hnR : n ≠ R) :
    ((if n ∈ Set.Ioo Q S then (1 : ℝ) else 0) - (if n ∈ Set.Ioo P R then (1 : ℝ) else 0)) =
      ((if n ∈ Set.Ioo R S then (1 : ℝ) else 0) - (if n ∈ Set.Ioo P Q then (1 : ℝ) else 0)) := by
  have ind_split : ∀ {A B C : ℝ}, A < B → B < C → n ≠ B →
      (if n ∈ Set.Ioo A C then (1 : ℝ) else 0) =
        (if n ∈ Set.Ioo A B then (1 : ℝ) else 0) + (if n ∈ Set.Ioo B C then (1 : ℝ) else 0) := by
    intro A B C hAB hBC hnB
    simp only [Set.mem_Ioo]
    rcases lt_trichotomy n B with hn | rfl | hn
    · have h1 : ¬ (B < n ∧ n < C) := fun h ↦ by linarith
      rw [ite_eq_right (fun h ↦ False.elim (h1 h)), add_zero]
      by_cases hAn : A < n
      · rw [ite_eq_left ⟨hAn, hn.trans hBC⟩, ite_eq_left ⟨hAn, hn⟩]
      · rw [ite_eq_right (fun h ↦ False.elim (hAn h.1)),
          ite_eq_right (fun h ↦ False.elim (hAn h.1))]
    · exact False.elim (hnB rfl)
    · have h1 : ¬ (A < n ∧ n < B) := fun h ↦ by linarith
      rw [ite_eq_right (fun h ↦ False.elim (h1 h)), zero_add]
      by_cases hnC : n < C
      · rw [ite_eq_left ⟨hAB.trans hn, hnC⟩, ite_eq_left ⟨hn, hnC⟩]
      · rw [ite_eq_right (fun h ↦ False.elim (hnC h.2)),
          ite_eq_right (fun h ↦ False.elim (hnC h.2))]
  have h1 := ind_split hPQ hQS hnQ
  have h2 := ind_split hPR hRS hnR
  linarith only [h1, h2]

/-- Helper: split a sum over `Fin M` ($M \ge 2$) into first ($0$), interior ($1 \le j < M - 1$),
and last ($M - 1$) values. -/
private lemma sum_fin_three_cases {M : ℕ} (hM : 2 ≤ M) (a b c : ℝ) :
    (∑ u : Fin M, if u.1 = 0 then a else if u.1 + 1 < M then b else c) =
      a + c + ((M - 2 : ℕ) : ℝ) * b := by
  have hrange : (∑ u : Fin M, if u.1 = 0 then a else if u.1 + 1 < M then b else c) =
      ∑ j ∈ Finset.range M, if j = 0 then a else if j + 1 < M then b else c :=
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ if j = 0 then a else if j + 1 < M then b else c) M
  have hset : Finset.range M = insert 0 (insert (M - 1) (Finset.Ico 1 (M - 1))) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange, hset,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Ico]; omega),
    Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
  have h0 : (if (0 : ℕ) = 0 then a else if (0 : ℕ) + 1 < M then b else c) = a := by simp
  have hlast : (if M - 1 = 0 then a else if (M - 1) + 1 < M then b else c) = c := by
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hmid : (∑ j ∈ Finset.Ico 1 (M - 1), if j = 0 then a else if j + 1 < M then b else c) =
      ((M - 2 : ℕ) : ℝ) * b := by
    have hcongr : (∑ j ∈ Finset.Ico 1 (M - 1),
        if j = 0 then a else if j + 1 < M then b else c) =
        ∑ _j ∈ Finset.Ico 1 (M - 1), b := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_Ico.mp hj
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [hcongr, Finset.sum_const, Nat.card_Ico 1 (M - 1), nsmul_eq_mul,
      show M - 1 - 1 = M - 2 by omega]
  rw [h0, hlast, hmid]
  ring

/-- Helper: per-symbol difference for a single `u₁ : Fin M₁` when stage-1 decodes to an
adjacent/higher symbol `v₂` shifted by `k ≥ 1` (`v₂ = u₂ + k`). -/
private lemma term_v2_pos_shift {M₁ M₂ : ℕ} (hM₁ : 2 ≤ M₁) {f₁ : Fin M₁ → ℝ} {f₂ : Fin M₂ → ℝ}
    {d₁ d₂ n : ℝ} {c₁_pow : Fin M₁ → ℝ} {c₂_pow : Fin M₂ → ℝ} {hGain : ℝ}
    {u₂ v₂ : Fin M₂} {k : ℕ} (hk1 : (1 : ℝ) ≤ (k : ℝ))
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hf₁_0_pos : 0 < f₁ ⟨0, by omega⟩) (hf₁_lt_half : 2 * f₁ ⟨M₁ - 1, by omega⟩ < d₂)
    (hv_diff : (v₂.1 : ℝ) - (u₂.1 : ℝ) = (k : ℝ)) (hv0 : 0 < v₂.1)
    (hpts : n ≠ (k : ℝ) * d₂ - d₁ / 2 ∧ n ≠ (k : ℝ) * d₂ + d₁ / 2)
    (u₁ : Fin M₁) (hf1_bounds : f₁ ⟨0, by omega⟩ ≤ f₁ u₁ ∧ f₁ u₁ ≤ f₁ ⟨M₁ - 1, by omega⟩)
    (hu_step : u₁.1 + 1 < M₁ → f₁ u₁ + d₁ ≤ f₁ ⟨M₁ - 1, by omega⟩)
    (h0_step : f₁ ⟨0, by omega⟩ + d₁ ≤ f₁ ⟨M₁ - 1, by omega⟩)
    (hv_iff : nearestIndex (by omega) f₂ ((c₁_pow u₁ + c₂_pow u₂) * hGain + n) = v₂ ↔
      (0 < v₂.1 → ((v₂.1 : ℝ) - (u₂.1 : ℝ) - 1 / 2) * d₂ - f₁ u₁ < n) ∧
      (v₂.1 + 1 < M₂ → n < ((v₂.1 : ℝ) - (u₂.1 : ℝ) + 1 / 2) * d₂ - f₁ u₁))
    (hy_err : nearestIndex (by omega) f₁ (f₁ u₁ + (n - ((v₂.1 : ℝ) - (u₂.1 : ℝ)) * d₂)) ≠ u₁ ↔
      ((0 < u₁.1 ∧ n - ((v₂.1 : ℝ) - (u₂.1 : ℝ)) * d₂ < -d₁ / 2) ∨
       (u₁.1 + 1 < M₁ ∧ d₁ / 2 < n - ((v₂.1 : ℝ) - (u₂.1 : ℝ)) * d₂)))
    (hn_err : nearestIndex (by omega) f₁ (f₁ u₁ + n) ≠ u₁ ↔
      ((0 < u₁.1 ∧ n < -d₁ / 2) ∨ (u₁.1 + 1 < M₁ ∧ d₁ / 2 < n))) :
    (if nearestIndex (by omega) f₂ ((c₁_pow u₁ + c₂_pow u₂) * hGain + n) = v₂
      then ((if nearestIndex (by omega) f₁
            (f₁ u₁ + (n - ((v₂.1 : ℝ) - (u₂.1 : ℝ)) * d₂)) ≠ u₁
          then (1 : ℝ) else 0) -
         (if nearestIndex (by omega) f₁ (f₁ u₁ + n) ≠ u₁ then (1 : ℝ) else 0))
      else 0) =
    if u₁.1 = 0 then
      -(if n ∈ Set.Ioo (((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩)
          ((k : ℝ) * d₂ + d₁ / 2) then (1 : ℝ) else 0)
    else if u₁.1 + 1 < M₁ then
      -(if n ∈ Set.Ioo ((k : ℝ) * d₂ - d₁ / 2) ((k : ℝ) * d₂ + d₁ / 2)
        then (1 : ℝ) else 0)
    else
      (if n ∈ Set.Ioo (((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩)
          ((k : ℝ) * d₂ - d₁ / 2) then (1 : ℝ) else 0) := by
  have hlo_pos : 0 < ((k : ℝ) - 1 / 2) * d₂ - f₁ u₁ := by nlinarith
  have hmid_lo : ((k : ℝ) - 1 / 2) * d₂ - f₁ u₁ < (k : ℝ) * d₂ - d₁ / 2 := by nlinarith
  simp only [hv_iff, hn_err, hv_diff]
  by_cases hu0 : u₁.1 = 0
  · have hu_eq : u₁ = ⟨0, by omega⟩ := Fin.ext hu0
    rw [ite_eq_left hu0, hu_eq]
    dsimp only
    have hsum_gap0 : d₁ / 2 + f₁ ⟨0, by omega⟩ < d₂ / 2 := by linarith [h0_step, hf₁_lt_half]
    have hmid_hi0 : (k : ℝ) * d₂ + d₁ / 2 < ((k : ℝ) + 1 / 2) * d₂ - f₁ ⟨0, by omega⟩ := by
      linarith
    by_cases hcond : (0 < v₂.1 → ((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩ < n) ∧
        (v₂.1 + 1 < M₂ → n < ((k : ℝ) + 1 / 2) * d₂ - f₁ ⟨0, by omega⟩)
    · have hlo' : ((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩ < n := hcond.1 hv0
      have hhi' : (0 : ℕ) + 1 < M₁ := by omega
      have hlo_gt_d1 : d₁ / 2 < n := by nlinarith [hf1_bounds.1]
      rw [ite_eq_left hcond, ite_eq_left (Or.inr ⟨hhi', hlo_gt_d1⟩)]
      by_cases hlt_hi : n < (k : ℝ) * d₂ + d₁ / 2
      · have hnot_err2 : ¬ ((0 < (0 : ℕ) ∧ n - (k : ℝ) * d₂ < -d₁ / 2) ∨
            (0 + 1 < M₁ ∧ d₁ / 2 < n - (k : ℝ) * d₂)) := by
          rintro (⟨h0, _⟩ | ⟨_, hgt⟩)
          · exact Nat.not_lt_zero 0 h0
          · linarith
        have hy_false : nearestIndex (by omega) f₁ (f₁ ⟨0, by omega⟩ + (n - (k : ℝ) * d₂)) =
            ⟨0, by omega⟩ := by
          by_contra hne
          have h1 := hy_err.mp (by simpa [hu_eq, hv_diff] using hne)
          rw [hu_eq, hv_diff] at h1
          exact hnot_err2 h1
        have hIoo : n ∈ Set.Ioo (((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩)
            ((k : ℝ) * d₂ + d₁ / 2) := ⟨hlo', hlt_hi⟩
        rw [ite_eq_right (not_not.mpr hy_false), ite_eq_left hIoo]
        ring
      · have hn_gt_hi : (k : ℝ) * d₂ + d₁ / 2 < n :=
          lt_of_le_of_ne (not_lt.mp hlt_hi) hpts.2.symm
        have herr2 : (0 < (0 : ℕ) ∧ n - (k : ℝ) * d₂ < -d₁ / 2) ∨
            (0 + 1 < M₁ ∧ d₁ / 2 < n - (k : ℝ) * d₂) := Or.inr ⟨hhi', by linarith⟩
        have hy_true : nearestIndex (by omega) f₁ (f₁ ⟨0, by omega⟩ + (n - (k : ℝ) * d₂)) ≠
            ⟨0, by omega⟩ := by
          have := hy_err.mpr (by simpa [hu_eq, hv_diff] using herr2)
          simpa [hu_eq, hv_diff] using this
        rw [ite_eq_left hy_true, ite_eq_right (fun h ↦ by linarith [h.2])]
        ring
    · rw [ite_eq_right hcond]
      by_cases hmem : n ∈ Set.Ioo (((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩)
          ((k : ℝ) * d₂ + d₁ / 2)
      · exfalso
        exact hcond ⟨fun _ ↦ hmem.1, fun _ ↦ by linarith [hmem.2, hmid_hi0]⟩
      · rw [ite_eq_right hmem]; ring
  · by_cases hulast : u₁.1 + 1 < M₁
    · rw [ite_eq_right hu0, ite_eq_left hulast]
      have hsum_gap : d₁ / 2 + f₁ u₁ < d₂ / 2 := by linarith [hu_step hulast, hf₁_lt_half]
      have hmid_hi : (k : ℝ) * d₂ + d₁ / 2 < ((k : ℝ) + 1 / 2) * d₂ - f₁ u₁ := by linarith
      by_cases hcond : (0 < v₂.1 → ((k : ℝ) - 1 / 2) * d₂ - f₁ u₁ < n) ∧
          (v₂.1 + 1 < M₂ → n < ((k : ℝ) + 1 / 2) * d₂ - f₁ u₁)
      · have hlo' : ((k : ℝ) - 1 / 2) * d₂ - f₁ u₁ < n := hcond.1 hv0
        have hn_gt_half : d₁ / 2 < n := by nlinarith
        rw [ite_eq_left hcond, ite_eq_left (Or.inr ⟨hulast, hn_gt_half⟩)]
        by_cases hmem : n ∈ Set.Ioo ((k : ℝ) * d₂ - d₁ / 2) ((k : ℝ) * d₂ + d₁ / 2)
        · have hnot_err2 : ¬ ((0 < u₁.1 ∧ n - (k : ℝ) * d₂ < -d₁ / 2) ∨
              (u₁.1 + 1 < M₁ ∧ d₁ / 2 < n - (k : ℝ) * d₂)) := by
            push Not
            exact ⟨fun _ ↦ by linarith [hmem.1], fun _ ↦ by linarith [hmem.2]⟩
          have hy_false : nearestIndex (by omega) f₁ (f₁ u₁ + (n - (k : ℝ) * d₂)) = u₁ := by
            by_contra hne
            exact hnot_err2 (by simpa [hv_diff] using hy_err.mp (by simpa [hv_diff] using hne))
          rw [ite_eq_right (not_not.mpr hy_false), ite_eq_left hmem]; ring
        · have herr2 : (0 < u₁.1 ∧ n - (k : ℝ) * d₂ < -d₁ / 2) ∨
              (u₁.1 + 1 < M₁ ∧ d₁ / 2 < n - (k : ℝ) * d₂) := by
            simp only [Set.mem_Ioo, not_and, not_lt] at hmem
            by_cases hleft : n < (k : ℝ) * d₂ - d₁ / 2
            · exact Or.inl ⟨by omega, by linarith⟩
            · have hright := hmem (lt_of_le_of_ne (not_lt.mp hleft) hpts.1.symm)
              have hgt_r := lt_of_le_of_ne hright hpts.2.symm
              exact Or.inr ⟨hulast, by linarith⟩
          have hy_true : nearestIndex (by omega) f₁ (f₁ u₁ + (n - (k : ℝ) * d₂)) ≠ u₁ := by
            simpa [hv_diff] using hy_err.mpr (by simpa [hv_diff] using herr2)
          rw [ite_eq_left hy_true, ite_eq_right hmem]; ring
      · rw [ite_eq_right hcond]
        by_cases hmem : n ∈ Set.Ioo ((k : ℝ) * d₂ - d₁ / 2) ((k : ℝ) * d₂ + d₁ / 2)
        · exact False.elim (hcond ⟨fun _ ↦ by linarith [hmem.1, hmid_lo],
            fun _ ↦ by linarith [hmem.2, hmid_hi]⟩)
        · rw [ite_eq_right hmem]; ring
    · have hu_val : u₁.1 = M₁ - 1 := by omega
      have hu_eq : u₁ = ⟨M₁ - 1, by omega⟩ := Fin.ext hu_val
      rw [ite_eq_right hu0, ite_eq_right hulast, hu_eq]
      dsimp only
      by_cases hcond : (0 < v₂.1 → ((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩ < n) ∧
          (v₂.1 + 1 < M₂ → n < ((k : ℝ) + 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩)
      · have hlo' : ((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩ < n := hcond.1 hv0
        have hn_gt_zero : 0 < n := by nlinarith [hf1_bounds.2]
        have hn_not_err : ¬ ((0 < M₁ - 1 ∧ n < -d₁ / 2) ∨
            ((M₁ - 1) + 1 < M₁ ∧ d₁ / 2 < n)) := by
          push Not; exact ⟨fun _ ↦ by linarith, fun h ↦ False.elim (by omega)⟩
        rw [ite_eq_left hcond, ite_eq_right hn_not_err]
        by_cases hlt_mid : n < (k : ℝ) * d₂ - d₁ / 2
        · have herr2 : (0 < M₁ - 1 ∧ n - (k : ℝ) * d₂ < -d₁ / 2) ∨
              ((M₁ - 1) + 1 < M₁ ∧ d₁ / 2 < n - (k : ℝ) * d₂) := Or.inl ⟨by omega, by linarith⟩
          have hy_true : nearestIndex (by omega) f₁ (f₁ ⟨M₁ - 1, by omega⟩ + (n - (k : ℝ) * d₂)) ≠
              ⟨M₁ - 1, by omega⟩ := by
            have := hy_err.mpr (by simpa [hu_eq, hv_diff] using herr2)
            simpa [hu_eq, hv_diff] using this
          have hIoo : n ∈ Set.Ioo (((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩)
              ((k : ℝ) * d₂ - d₁ / 2) := ⟨hlo', hlt_mid⟩
          rw [ite_eq_left hy_true, ite_eq_left hIoo]
          ring
        · have hn_gt_mid : (k : ℝ) * d₂ - d₁ / 2 < n :=
            lt_of_le_of_ne (not_lt.mp hlt_mid) hpts.1.symm
          have hnot_err2 : ¬ ((0 < M₁ - 1 ∧ n - (k : ℝ) * d₂ < -d₁ / 2) ∨
              ((M₁ - 1) + 1 < M₁ ∧ d₁ / 2 < n - (k : ℝ) * d₂)) := by
            push Not; exact ⟨fun _ ↦ by linarith, fun h ↦ False.elim (by omega)⟩
          have hy_false : nearestIndex (by omega) f₁ (f₁ ⟨M₁ - 1, by omega⟩ + (n - (k : ℝ) * d₂)) =
              ⟨M₁ - 1, by omega⟩ := by
            by_contra hne
            have := hy_err.mp (by simpa [hu_eq, hv_diff] using hne)
            exact hnot_err2 (by simpa [hu_eq, hv_diff] using this)
          rw [ite_eq_right (not_not.mpr hy_false), ite_eq_right (fun h ↦ by linarith [h.2])]
          ring
      · rw [ite_eq_right hcond]
        by_cases hmem : n ∈ Set.Ioo (((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩)
            ((k : ℝ) * d₂ - d₁ / 2)
        · exfalso
          refine hcond ⟨fun _ ↦ hmem.1, fun _ ↦ ?_⟩
          have hmid_last : (k : ℝ) * d₂ - d₁ / 2 <
              ((k : ℝ) + 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩ := by
            nlinarith [hf₁_lt_half]
          linarith [hmem.2, hmid_last]
        · rw [ite_eq_right hmem]

/-- Helper: per-symbol difference for a single `u₁ : Fin M₁` when stage-1 decodes to a lower
symbol `v₂` shifted by `k ≥ 1` (`v₂ = u₂ - k`). -/
private lemma term_v2_neg_shift {M₁ M₂ : ℕ} (hM₁ : 2 ≤ M₁) {f₁ : Fin M₁ → ℝ} {f₂ : Fin M₂ → ℝ}
    {d₁ d₂ n : ℝ} {c₁_pow : Fin M₁ → ℝ} {c₂_pow : Fin M₂ → ℝ} {hGain : ℝ}
    {u₂ v₂ : Fin M₂} {k : ℕ} (hk1 : (1 : ℝ) ≤ (k : ℝ))
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hf₁_0_pos : 0 < f₁ ⟨0, by omega⟩) (hf₁_lt_half : 2 * f₁ ⟨M₁ - 1, by omega⟩ < d₂)
    (hd₁_lt_half : d₁ < d₂ / 2)
    (hv_diff : (v₂.1 : ℝ) - (u₂.1 : ℝ) = -(k : ℝ)) (hvlast : v₂.1 + 1 < M₂)
    (hpts : n ≠ -(k : ℝ) * d₂ - d₁ / 2 ∧ n ≠ -(k : ℝ) * d₂ + d₁ / 2)
    (u₁ : Fin M₁) (hf1_bounds : f₁ ⟨0, by omega⟩ ≤ f₁ u₁ ∧ f₁ u₁ ≤ f₁ ⟨M₁ - 1, by omega⟩)
    (hu_step : u₁.1 + 1 < M₁ → f₁ u₁ + d₁ ≤ f₁ ⟨M₁ - 1, by omega⟩)
    (h0_step : f₁ ⟨0, by omega⟩ + d₁ ≤ f₁ ⟨M₁ - 1, by omega⟩)
    (hv_iff : nearestIndex (by omega) f₂ ((c₁_pow u₁ + c₂_pow u₂) * hGain + n) = v₂ ↔
      (0 < v₂.1 → ((v₂.1 : ℝ) - (u₂.1 : ℝ) - 1 / 2) * d₂ - f₁ u₁ < n) ∧
      (v₂.1 + 1 < M₂ → n < ((v₂.1 : ℝ) - (u₂.1 : ℝ) + 1 / 2) * d₂ - f₁ u₁))
    (hy_err : nearestIndex (by omega) f₁ (f₁ u₁ + (n - ((v₂.1 : ℝ) - (u₂.1 : ℝ)) * d₂)) ≠ u₁ ↔
      ((0 < u₁.1 ∧ n - ((v₂.1 : ℝ) - (u₂.1 : ℝ)) * d₂ < -d₁ / 2) ∨
       (u₁.1 + 1 < M₁ ∧ d₁ / 2 < n - ((v₂.1 : ℝ) - (u₂.1 : ℝ)) * d₂)))
    (hn_err : nearestIndex (by omega) f₁ (f₁ u₁ + n) ≠ u₁ ↔
      ((0 < u₁.1 ∧ n < -d₁ / 2) ∨ (u₁.1 + 1 < M₁ ∧ d₁ / 2 < n))) :
    (if nearestIndex (by omega) f₂ ((c₁_pow u₁ + c₂_pow u₂) * hGain + n) = v₂
      then ((if nearestIndex (by omega) f₁
            (f₁ u₁ + (n - ((v₂.1 : ℝ) - (u₂.1 : ℝ)) * d₂)) ≠ u₁
          then (1 : ℝ) else 0) -
         (if nearestIndex (by omega) f₁ (f₁ u₁ + n) ≠ u₁ then (1 : ℝ) else 0))
      else 0) =
    if u₁.1 = 0 then
      (if n ∈ Set.Ioo (-(k : ℝ) * d₂ + d₁ / 2)
          (-((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩) then (1 : ℝ) else 0)
    else if u₁.1 + 1 < M₁ then
      -(if n ∈ Set.Ioo (-(k : ℝ) * d₂ - d₁ / 2) (-(k : ℝ) * d₂ + d₁ / 2)
        then (1 : ℝ) else 0)
    else
      -(if n ∈ Set.Ioo (-(k : ℝ) * d₂ - d₁ / 2)
          (-((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩) then (1 : ℝ) else 0) := by
  have hhi_neg : (-((k : ℝ) - 1 / 2) * d₂ - f₁ u₁) < 0 := by nlinarith [hf1_bounds.1]
  have hmid_lo : (-(k : ℝ) - 1 / 2) * d₂ - f₁ u₁ < -(k : ℝ) * d₂ - d₁ / 2 := by
    nlinarith [hf1_bounds.2]
  simp only [hv_iff, hn_err, hv_diff]
  have hrew1 : (-(k : ℝ) + 1 / 2) * d₂ = -((k : ℝ) - 1 / 2) * d₂ := by ring
  have hrew2 : n - -(k : ℝ) * d₂ = n + (k : ℝ) * d₂ := by ring
  rw [hrew1, hrew2]
  by_cases hu0 : u₁.1 = 0
  · have hu_eq : u₁ = ⟨0, by omega⟩ := Fin.ext hu0
    rw [ite_eq_left hu0, hu_eq]
    dsimp only
    have hsum_gap0 : d₁ / 2 + f₁ ⟨0, by omega⟩ < d₂ / 2 := by linarith [h0_step, hf₁_lt_half]
    have hmid_hi0 : -(k : ℝ) * d₂ + d₁ / 2 < -((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩ := by
      linarith
    by_cases hcond : (0 < v₂.1 → (-(k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩ < n) ∧
        (v₂.1 + 1 < M₂ → n < -((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩)
    · have hhi' : n < -((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩ := hcond.2 hvlast
      have hn_not_err : ¬ ((0 < (0 : ℕ) ∧ n < -d₁ / 2) ∨ (0 + 1 < M₁ ∧ d₁ / 2 < n)) := by
        push Not
        exact ⟨fun h ↦ False.elim (Nat.not_lt_zero 0 h), fun _ ↦ by nlinarith [hf1_bounds.1]⟩
      rw [ite_eq_left hcond, ite_eq_right hn_not_err]
      by_cases hgt_mid : -(k : ℝ) * d₂ + d₁ / 2 < n
      · have herr2 : (0 < (0 : ℕ) ∧ n + (k : ℝ) * d₂ < -d₁ / 2) ∨
            (0 + 1 < M₁ ∧ d₁ / 2 < n + (k : ℝ) * d₂) := Or.inr ⟨by omega, by linarith⟩
        have hy_true : nearestIndex (by omega) f₁ (f₁ ⟨0, by omega⟩ + (n + (k : ℝ) * d₂)) ≠
            ⟨0, by omega⟩ := by
          have := hy_err.mpr (by simpa [hu_eq, hv_diff, hrew2] using herr2)
          simpa [hu_eq, hv_diff, hrew2] using this
        have hIoo : n ∈ Set.Ioo (-(k : ℝ) * d₂ + d₁ / 2)
            (-((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩) := ⟨hgt_mid, hhi'⟩
        rw [ite_eq_left hy_true, ite_eq_left hIoo]
        ring
      · have hlt_mid : n < -(k : ℝ) * d₂ + d₁ / 2 :=
          lt_of_le_of_ne (not_lt.mp hgt_mid) hpts.2
        have hnot_err2 : ¬ ((0 < (0 : ℕ) ∧ n + (k : ℝ) * d₂ < -d₁ / 2) ∨
            (0 + 1 < M₁ ∧ d₁ / 2 < n + (k : ℝ) * d₂)) := by
          push Not; exact ⟨fun h ↦ False.elim (Nat.not_lt_zero 0 h), fun _ ↦ by linarith⟩
        have hy_false : nearestIndex (by omega) f₁ (f₁ ⟨0, by omega⟩ + (n + (k : ℝ) * d₂)) =
            ⟨0, by omega⟩ := by
          by_contra hne
          have := hy_err.mp (by simpa [hu_eq, hv_diff, hrew2] using hne)
          exact hnot_err2 (by simpa [hu_eq, hv_diff, hrew2] using this)
        rw [ite_eq_right (not_not.mpr hy_false), ite_eq_right (fun h ↦ by linarith [h.1])]
        ring
    · rw [ite_eq_right hcond]
      by_cases hmem : n ∈ Set.Ioo (-(k : ℝ) * d₂ + d₁ / 2)
          (-((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩)
      · exact False.elim
          (hcond ⟨fun _ ↦ by nlinarith [hmem.1, hf1_bounds.1, hf₁_lt_half], fun _ ↦ hmem.2⟩)
      · rw [ite_eq_right hmem]
  · by_cases hulast : u₁.1 + 1 < M₁
    · rw [ite_eq_right hu0, ite_eq_left hulast]
      have hsum_gap : d₁ / 2 + f₁ u₁ < d₂ / 2 := by linarith [hu_step hulast, hf₁_lt_half]
      have hmid_hi : -(k : ℝ) * d₂ + d₁ / 2 < -((k : ℝ) - 1 / 2) * d₂ - f₁ u₁ := by linarith
      by_cases hcond : (0 < v₂.1 → (-(k : ℝ) - 1 / 2) * d₂ - f₁ u₁ < n) ∧
          (v₂.1 + 1 < M₂ → n < -((k : ℝ) - 1 / 2) * d₂ - f₁ u₁)
      · have hhi' : n < -((k : ℝ) - 1 / 2) * d₂ - f₁ u₁ := hcond.2 hvlast
        have hn_lt_neg : n < -d₁ / 2 := by nlinarith
        rw [ite_eq_left hcond, ite_eq_left (Or.inl ⟨by omega, hn_lt_neg⟩)]
        by_cases hmem : n ∈ Set.Ioo (-(k : ℝ) * d₂ - d₁ / 2) (-(k : ℝ) * d₂ + d₁ / 2)
        · have hnot_err2 : ¬ ((0 < u₁.1 ∧ n + (k : ℝ) * d₂ < -d₁ / 2) ∨
              (u₁.1 + 1 < M₁ ∧ d₁ / 2 < n + (k : ℝ) * d₂)) := by
            push Not
            exact ⟨fun _ ↦ by linarith [hmem.1], fun _ ↦ by linarith [hmem.2]⟩
          have hy_false : nearestIndex (by omega) f₁ (f₁ u₁ + (n + (k : ℝ) * d₂)) = u₁ := by
            by_contra hne
            have := hy_err.mp (by simpa [hv_diff, hrew2] using hne)
            exact hnot_err2 (by simpa [hv_diff, hrew2] using this)
          rw [ite_eq_right (not_not.mpr hy_false), ite_eq_left hmem]; ring
        · have herr2 : (0 < u₁.1 ∧ n + (k : ℝ) * d₂ < -d₁ / 2) ∨
              (u₁.1 + 1 < M₁ ∧ d₁ / 2 < n + (k : ℝ) * d₂) := by
            simp only [Set.mem_Ioo, not_and, not_lt] at hmem
            by_cases hleft : n < -(k : ℝ) * d₂ - d₁ / 2
            · exact Or.inl ⟨by omega, by linarith⟩
            · have hright := hmem (lt_of_le_of_ne (not_lt.mp hleft) hpts.1.symm)
              have hgt_r := lt_of_le_of_ne hright hpts.2.symm
              exact Or.inr ⟨hulast, by linarith⟩
          have hy_true : nearestIndex (by omega) f₁ (f₁ u₁ + (n + (k : ℝ) * d₂)) ≠ u₁ := by
            simpa [hv_diff, hrew2] using hy_err.mpr (by simpa [hv_diff, hrew2] using herr2)
          rw [ite_eq_left hy_true, ite_eq_right hmem]; ring
      · rw [ite_eq_right hcond]
        by_cases hmem : n ∈ Set.Ioo (-(k : ℝ) * d₂ - d₁ / 2) (-(k : ℝ) * d₂ + d₁ / 2)
        · exact False.elim (hcond ⟨fun _ ↦ by linarith [hmem.1, hmid_lo],
            fun _ ↦ by linarith [hmem.2, hmid_hi]⟩)
        · rw [ite_eq_right hmem]; ring
    · have hu_val : u₁.1 = M₁ - 1 := by omega
      have hu_eq : u₁ = ⟨M₁ - 1, by omega⟩ := Fin.ext hu_val
      rw [ite_eq_right hu0, ite_eq_right hulast, hu_eq]
      dsimp only
      by_cases hcond : (0 < v₂.1 →
            (-(k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩ < n) ∧
          (v₂.1 + 1 < M₂ → n < -((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩)
      · have hhi' : n < -((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩ := hcond.2 hvlast
        have hn_lt_neg : n < -d₁ / 2 := by
          have : d₁ / 2 < ((k : ℝ) - 1 / 2) * d₂ + f₁ ⟨M₁ - 1, by omega⟩ := by
            nlinarith [hk1, hd₁_lt_half, hf1_bounds.2, hf₁_0_pos]
          linarith
        rw [ite_eq_left hcond, ite_eq_left (Or.inl ⟨by omega, hn_lt_neg⟩)]
        by_cases hlt_mid : n < -(k : ℝ) * d₂ - d₁ / 2
        · have herr2 : (0 < M₁ - 1 ∧ n + (k : ℝ) * d₂ < -d₁ / 2) ∨
              ((M₁ - 1) + 1 < M₁ ∧ d₁ / 2 < n + (k : ℝ) * d₂) := Or.inl ⟨by omega, by linarith⟩
          have hy_true : nearestIndex (by omega) f₁ (f₁ ⟨M₁ - 1, by omega⟩ + (n + (k : ℝ) * d₂)) ≠
              ⟨M₁ - 1, by omega⟩ := by
            have := hy_err.mpr (by simpa [hu_eq, hv_diff, hrew2] using herr2)
            simpa [hu_eq, hv_diff, hrew2] using this
          rw [ite_eq_left hy_true, ite_eq_right (fun h ↦ by linarith [h.1])]
          ring
        · have hgt_mid : -(k : ℝ) * d₂ - d₁ / 2 < n :=
            lt_of_le_of_ne (not_lt.mp hlt_mid) hpts.1.symm
          have hnot_err2 : ¬ ((0 < M₁ - 1 ∧ n + (k : ℝ) * d₂ < -d₁ / 2) ∨
              ((M₁ - 1) + 1 < M₁ ∧ d₁ / 2 < n + (k : ℝ) * d₂)) := by
            push Not; exact ⟨fun _ ↦ by linarith, fun h ↦ False.elim (by omega)⟩
          have hy_false : nearestIndex (by omega) f₁ (f₁ ⟨M₁ - 1, by omega⟩ + (n + (k : ℝ) * d₂)) =
              ⟨M₁ - 1, by omega⟩ := by
            by_contra hne
            have := hy_err.mp (by simpa [hu_eq, hv_diff, hrew2] using hne)
            exact hnot_err2 (by simpa [hu_eq, hv_diff, hrew2] using this)
          have hIoo : n ∈ Set.Ioo (-(k : ℝ) * d₂ - d₁ / 2)
              (-((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩) := ⟨hgt_mid, hhi'⟩
          rw [ite_eq_right (not_not.mpr hy_false), ite_eq_left hIoo]
          ring
      · rw [ite_eq_right hcond]
        by_cases hmem : n ∈ Set.Ioo (-(k : ℝ) * d₂ - d₁ / 2)
            (-((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩)
        · exact False.elim
            (hcond ⟨fun _ ↦ by nlinarith [hmem.1, hf₁_lt_half, hd₁_lt_half], fun _ ↦ hmem.2⟩)
        · rw [ite_eq_right hmem]; ring

/-- Helper: exact finite-boundary-adjusted indicator decomposition of the per-symbol error
difference for `u₁ : Fin M₁` and `u₂ : Fin M₂`, holding at every non-boundary noise
realization `n : ℝ`. -/
private lemma indicator_sic_sub_pam_eq {η₁ η₂ : ℕ} (hη₁ : 1 ≤ η₁) (hη₂ : 1 ≤ η₂)
    (c₁ : UserConstellation η₁) (c₂ : UserConstellation η₂)
    {lam1 lam2 hGain : ℝ} (hc₁ : c₁.IsUniformlySpaced lam1) (hc₂ : c₂.IsUniformlySpaced lam2)
    (hc₁_pos : 0 < c₁.power ⟨0, Nat.two_pow_pos η₁⟩) (hh : 0 < hGain)
    (hsep : 2 * c₁.power ⟨2 ^ η₁ - 1, Nat.sub_lt (Nat.two_pow_pos η₁) Nat.one_pos⟩ < lam2)
    (u₂ : Fin (2 ^ η₂)) :
    ∃ B : Set ℝ, B.Finite ∧ ∀ n ∉ B,
      ∑ u₁ : Fin (2 ^ η₁),
        ((if nearestIndex (Nat.two_pow_pos η₁) (fun v₁ ↦ hGain * c₁.power v₁)
              ((c₁.power u₁ + c₂.power u₂) * hGain + n -
                hGain * c₂.power (nearestIndex (Nat.two_pow_pos η₂) (fun v₂ ↦ hGain * c₂.power v₂)
                  ((c₁.power u₁ + c₂.power u₂) * hGain + n))) ≠ u₁ then (1 : ℝ) else 0) -
         (if nearestIndex (Nat.two_pow_pos η₁) (fun v₁ ↦ hGain * c₁.power v₁)
              (hGain * c₁.power u₁ + n) ≠ u₁ then (1 : ℝ) else 0)) =
      (∑ k ∈ Finset.Icc 1 (2 ^ η₂ - 1 - u₂.1),
        ((if n ∈ Set.Ioo (((k : ℝ) - 1 / 2) * (lam2 * hGain) -
            hGain * c₁.power ⟨2 ^ η₁ - 1, Nat.sub_lt (Nat.two_pow_pos η₁) Nat.one_pos⟩)
            (((k : ℝ) - 1 / 2) * (lam2 * hGain) - hGain * c₁.power ⟨0, Nat.two_pow_pos η₁⟩)
          then (1 : ℝ) else 0) -
         ((2 ^ η₁ - 1 : ℕ) : ℝ) *
           (if n ∈ Set.Ioo ((k : ℝ) * (lam2 * hGain) - (lam1 * hGain) / 2)
               ((k : ℝ) * (lam2 * hGain) + (lam1 * hGain) / 2)
            then (1 : ℝ) else 0))) +
      (∑ k ∈ Finset.Icc 1 u₂.1,
        ((if n ∈ Set.Ioo (-((k : ℝ) - 1 / 2) * (lam2 * hGain) -
            hGain * c₁.power ⟨2 ^ η₁ - 1, Nat.sub_lt (Nat.two_pow_pos η₁) Nat.one_pos⟩)
            (-((k : ℝ) - 1 / 2) * (lam2 * hGain) - hGain * c₁.power ⟨0, Nat.two_pow_pos η₁⟩)
          then (1 : ℝ) else 0) -
         ((2 ^ η₁ - 1 : ℕ) : ℝ) *
           (if n ∈ Set.Ioo (-(k : ℝ) * (lam2 * hGain) - (lam1 * hGain) / 2)
               (-(k : ℝ) * (lam2 * hGain) + (lam1 * hGain) / 2)
            then (1 : ℝ) else 0))) := by
  let M₁ := 2 ^ η₁
  let M₂ := 2 ^ η₂
  have hM₁ : 2 ≤ M₁ := Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega))
  have hM₂ : 2 ≤ M₂ := Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega))
  let d₁ := lam1 * hGain
  let d₂ := lam2 * hGain
  have hd₁ : 0 < d₁ := mul_pos hc₁.1 hh
  have hd₂ : 0 < d₂ := mul_pos hc₂.1 hh
  let f₁ : Fin M₁ → ℝ := fun v₁ ↦ hGain * c₁.power v₁
  let f₂ : Fin M₂ → ℝ := fun v₂ ↦ hGain * c₂.power v₂
  have hf₁_prog : ∀ v₁ : Fin M₁, f₁ v₁ = f₁ ⟨0, by omega⟩ + (v₁.1 : ℝ) * d₁ := by
    intro v₁; dsimp only [f₁, d₁]; rw [c₁.power_eq_of_isUniformlySpaced hc₁ v₁]; ring
  have hf₂_prog : ∀ v₂ : Fin M₂, f₂ v₂ = f₂ ⟨0, by omega⟩ + (v₂.1 : ℝ) * d₂ := by
    intro v₂; dsimp only [f₂, d₂]; rw [c₂.power_eq_of_isUniformlySpaced hc₂ v₂]; ring
  have hf₁_0_pos : 0 < f₁ ⟨0, by omega⟩ := mul_pos hh hc₁_pos
  have hs_max : f₁ ⟨M₁ - 1, by omega⟩ = f₁ ⟨0, by omega⟩ + ((M₁ - 1 : ℕ) : ℝ) * d₁ :=
    hf₁_prog ⟨M₁ - 1, by omega⟩
  have h1_le_M1 : (1 : ℝ) ≤ ((M₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M₁ - 1)
  have hf₁_lt_half : 2 * f₁ ⟨M₁ - 1, by omega⟩ < d₂ := by dsimp only [f₁, d₂]; nlinarith
  have hd₁_lt_half : d₁ < d₂ / 2 := by nlinarith
  let pts : Finset ℝ :=
    (Finset.univ.biUnion fun u₁ : Fin M₁ ↦
      ({-d₁ / 2, d₁ / 2} : Finset ℝ) ∪
      (Finset.univ.biUnion fun v₂ : Fin M₂ ↦
        ({((v₂.1 : ℝ) - (u₂.1 : ℝ) - 1 / 2) * d₂ - f₁ u₁,
          ((v₂.1 : ℝ) - (u₂.1 : ℝ) + 1 / 2) * d₂ - f₁ u₁,
          ((v₂.1 : ℝ) - (u₂.1 : ℝ)) * d₂ - d₁ / 2,
          ((v₂.1 : ℝ) - (u₂.1 : ℝ)) * d₂ + d₁ / 2} : Finset ℝ))) ∪
    (Finset.Icc 1 (M₂ - 1 - u₂.1)).biUnion (fun k ↦
      ({((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩,
        ((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩,
        (k : ℝ) * d₂ - d₁ / 2,
        (k : ℝ) * d₂ + d₁ / 2} : Finset ℝ)) ∪
    (Finset.Icc 1 u₂.1).biUnion (fun k ↦
      ({-((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩,
        -((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩,
        -(k : ℝ) * d₂ - d₁ / 2,
        -(k : ℝ) * d₂ + d₁ / 2} : Finset ℝ))
  refine ⟨↑pts, pts.finite_toSet, fun n hnB ↦ ?_⟩
  have hnot_mem : ∀ x ∈ pts, n ≠ x := fun x hx hnx ↦ hnB (by simpa [hnx] using hx)
  have hmem_u1 (u₁ : Fin M₁) (v₂ : Fin M₂) :
      n ≠ -d₁ / 2 ∧ n ≠ d₁ / 2 ∧
      n ≠ ((v₂.1 : ℝ) - (u₂.1 : ℝ) - 1 / 2) * d₂ - f₁ u₁ ∧
      n ≠ ((v₂.1 : ℝ) - (u₂.1 : ℝ) + 1 / 2) * d₂ - f₁ u₁ ∧
      n ≠ ((v₂.1 : ℝ) - (u₂.1 : ℝ)) * d₂ - d₁ / 2 ∧
      n ≠ ((v₂.1 : ℝ) - (u₂.1 : ℝ)) * d₂ + d₁ / 2 := by
    have h1 : -d₁ / 2 ∈ pts :=
      Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨u₁, Finset.mem_univ _, Finset.mem_union_left _ (by simp)⟩))
    have h2 : d₁ / 2 ∈ pts :=
      Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨u₁, Finset.mem_univ _, Finset.mem_union_left _ (by simp)⟩))
    have h3 : ((v₂.1 : ℝ) - (u₂.1 : ℝ) - 1 / 2) * d₂ - f₁ u₁ ∈ pts :=
      Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨u₁, Finset.mem_univ _, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨v₂, Finset.mem_univ _, by simp⟩)⟩))
    have h4 : ((v₂.1 : ℝ) - (u₂.1 : ℝ) + 1 / 2) * d₂ - f₁ u₁ ∈ pts :=
      Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨u₁, Finset.mem_univ _, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨v₂, Finset.mem_univ _, by simp⟩)⟩))
    have h5 : ((v₂.1 : ℝ) - (u₂.1 : ℝ)) * d₂ - d₁ / 2 ∈ pts :=
      Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨u₁, Finset.mem_univ _, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨v₂, Finset.mem_univ _, by simp⟩)⟩))
    have h6 : ((v₂.1 : ℝ) - (u₂.1 : ℝ)) * d₂ + d₁ / 2 ∈ pts :=
      Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨u₁, Finset.mem_univ _, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨v₂, Finset.mem_univ _, by simp⟩)⟩))
    exact ⟨hnot_mem _ h1, hnot_mem _ h2, hnot_mem _ h3, hnot_mem _ h4, hnot_mem _ h5,
      hnot_mem _ h6⟩
  have hmem_pos {k : ℕ} (hk : k ∈ Finset.Icc 1 (M₂ - 1 - u₂.1)) :
      n ≠ ((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩ ∧
      n ≠ ((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩ ∧
      n ≠ (k : ℝ) * d₂ - d₁ / 2 ∧
      n ≠ (k : ℝ) * d₂ + d₁ / 2 := by
    have ha : ((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩ ∈ pts :=
      Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨k, hk, by simp⟩))
    have hb : ((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩ ∈ pts :=
      Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨k, hk, by simp⟩))
    have hc : (k : ℝ) * d₂ - d₁ / 2 ∈ pts :=
      Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨k, hk, by simp⟩))
    have hd : (k : ℝ) * d₂ + d₁ / 2 ∈ pts :=
      Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨k, hk, by simp⟩))
    exact ⟨hnot_mem _ ha, hnot_mem _ hb, hnot_mem _ hc, hnot_mem _ hd⟩
  have hmem_neg {k : ℕ} (hk : k ∈ Finset.Icc 1 u₂.1) :
      n ≠ -((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩ ∧
      n ≠ -((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩ ∧
      n ≠ -(k : ℝ) * d₂ - d₁ / 2 ∧
      n ≠ -(k : ℝ) * d₂ + d₁ / 2 := by
    have ha : -((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩ ∈ pts :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk, by simp⟩)
    have hb : -((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩ ∈ pts :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk, by simp⟩)
    have hc : -(k : ℝ) * d₂ - d₁ / 2 ∈ pts :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk, by simp⟩)
    have hd : -(k : ℝ) * d₂ + d₁ / 2 ∈ pts :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk, by simp⟩)
    exact ⟨hnot_mem _ ha, hnot_mem _ hb, hnot_mem _ hc, hnot_mem _ hd⟩
  have hv₂_eq_iff (u₁ : Fin M₁) (v₂ : Fin M₂) :
      nearestIndex (Nat.two_pow_pos η₂) f₂ ((c₁.power u₁ + c₂.power u₂) * hGain + n) = v₂ ↔
      ((0 < v₂.1 → ((v₂.1 : ℝ) - (u₂.1 : ℝ) - 1 / 2) * d₂ - f₁ u₁ < n) ∧
       (v₂.1 + 1 < M₂ → n < ((v₂.1 : ℝ) - (u₂.1 : ℝ) + 1 / 2) * d₂ - f₁ u₁)) := by
    have hy_eq : (c₁.power u₁ + c₂.power u₂) * hGain + n = f₂ u₂ + f₁ u₁ + n := by
      dsimp only [f₁, f₂]; ring
    have hpts := (hmem_u1 u₁ v₂).2.2
    rw [hy_eq]
    by_cases hv0 : v₂.1 = 0
    · have hv_eq : v₂ = ⟨0, by omega⟩ := Fin.ext hv0
      have hm := pam_nearestIndex_zero_iff hM₂ hd₂ hf₂_prog (f₂ u₂ + f₁ u₁ + n)
      have hn' : n ≠ (0 - (u₂.1 : ℝ) + 1 / 2) * d₂ - f₁ u₁ := by
        simpa [hv0] using hpts.2.1
      have hf_diff : f₂ u₂ = f₂ ⟨0, by omega⟩ + (u₂.1 : ℝ) * d₂ := hf₂_prog u₂
      rw [hv_eq]
      constructor
      · intro hdec
        refine ⟨fun h ↦ False.elim (Nat.not_lt_zero 0 h), fun _ ↦ ?_⟩
        by_contra hge
        have hgt : f₂ ⟨0, by omega⟩ + d₂ / 2 < f₂ u₂ + f₁ u₁ + n := by
          have hge' : ¬ n < (0 - (u₂.1 : ℝ) + 1 / 2) * d₂ - f₁ u₁ := by simpa using hge
          have : (0 - (u₂.1 : ℝ) + 1 / 2) * d₂ - f₁ u₁ < n :=
            lt_of_le_of_ne (not_lt.mp hge') hn'.symm
          linarith only [this, hf_diff]
        exact hm.2 hgt hdec
      · rintro ⟨_, hhi⟩
        have hhi' := hhi (by dsimp only; omega)
        have hlt : f₂ u₂ + f₁ u₁ + n < f₂ ⟨0, by omega⟩ + d₂ / 2 := by
          dsimp only at hhi'; linarith only [hhi', hf_diff]
        exact hm.1 hlt
    · by_cases hvlast : v₂.1 + 1 < M₂
      · have hm := pam_nearestIndex_interior_iff hM₂ hd₂ hf₂_prog v₂ (by omega) hvlast
          (f₂ u₂ + f₁ u₁ + n)
        have hf_diff : f₂ u₂ - f₂ v₂ = ((u₂.1 : ℝ) - (v₂.1 : ℝ)) * d₂ := by
          rw [hf₂_prog u₂, hf₂_prog v₂]; ring
        constructor
        · intro hdec
          refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
          · by_contra hle
            have hlt_n := lt_of_le_of_ne (not_lt.mp hle) hpts.1
            exact hm.2 (Or.inl (by linarith only [hlt_n, hf_diff])) hdec
          · by_contra hle
            have hgt_n := lt_of_le_of_ne (not_lt.mp hle) hpts.2.1.symm
            exact hm.2 (Or.inr (by linarith only [hgt_n, hf_diff])) hdec
        · rintro ⟨hlo, hhi⟩
          have h1 := hlo (by omega)
          have h2 := hhi hvlast
          exact hm.1 ⟨by linarith only [h1, hf_diff], by linarith only [h2, hf_diff]⟩
      · have hv_val : v₂.1 = M₂ - 1 := by omega
        have hv_eq : v₂ = ⟨M₂ - 1, by omega⟩ := Fin.ext hv_val
        have hm := pam_nearestIndex_last_iff hM₂ hd₂ hf₂_prog (f₂ u₂ + f₁ u₁ + n)
        have hf_diff : f₂ u₂ - f₂ ⟨M₂ - 1, by omega⟩ = ((u₂.1 : ℝ) - (v₂.1 : ℝ)) * d₂ := by
          rw [hf₂_prog u₂, hf₂_prog ⟨M₂ - 1, by omega⟩, hv_val]
          ring
        constructor
        · intro hdec
          refine ⟨fun _ ↦ ?_, fun h ↦ False.elim (hvlast h)⟩
          by_contra hle
          have hlt_n := lt_of_le_of_ne (not_lt.mp hle) hpts.1
          have hlt : f₂ u₂ + f₁ u₁ + n < f₂ ⟨M₂ - 1, by omega⟩ - d₂ / 2 := by
            linarith only [hlt_n, hf_diff]
          exact hm.2 hlt (by simpa [hv_eq] using hdec)
        · rintro ⟨hlo, _⟩
          have h1 := hlo (by omega)
          have hgt : f₂ ⟨M₂ - 1, by omega⟩ - d₂ / 2 < f₂ u₂ + f₁ u₁ + n := by
            linarith only [h1, hf_diff]
          rw [hv_eq]
          exact hm.1 hgt
  have hpam_err_iff (u₁ : Fin M₁) (y : ℝ) (hy_ne_lo : y ≠ -d₁ / 2) (hy_ne_hi : y ≠ d₁ / 2) :
      nearestIndex (Nat.two_pow_pos η₁) f₁ (f₁ u₁ + y) ≠ u₁ ↔
        ((0 < u₁.1 ∧ y < -d₁ / 2) ∨ (u₁.1 + 1 < M₁ ∧ d₁ / 2 < y)) := by
    by_cases hu0 : u₁.1 = 0
    · have hu_eq : u₁ = ⟨0, by omega⟩ := Fin.ext hu0
      rw [hu_eq]
      have hm := pam_nearestIndex_zero_iff hM₁ hd₁ hf₁_prog (f₁ ⟨0, by omega⟩ + y)
      constructor
      · intro hne
        by_contra hnot
        push Not at hnot
        have hlt_y : y < d₁ / 2 := by
          rcases lt_or_eq_of_le (hnot.2 (by dsimp only; omega)) with h | rfl
          · exact h
          · exact False.elim (hy_ne_hi rfl)
        exact hne (hm.1 (by linarith only [hlt_y]))
      · rintro (⟨h0, _⟩ | ⟨_, hgt⟩)
        · exact False.elim (Nat.not_lt_zero 0 h0)
        · exact hm.2 (by linarith only [hgt])
    · by_cases hulast : u₁.1 + 1 < M₁
      · have hm := pam_nearestIndex_interior_iff hM₁ hd₁ hf₁_prog u₁ (by omega) hulast (f₁ u₁ + y)
        constructor
        · intro hne
          rcases lt_trichotomy y (-d₁ / 2) with hlo | hlo_eq | hlo_gt
          · exact Or.inl ⟨by omega, hlo⟩
          · exact False.elim (hy_ne_lo hlo_eq)
          · rcases lt_trichotomy y (d₁ / 2) with hhi | hhi_eq | hhi_gt
            · exact False.elim (hne (hm.1 ⟨by linarith only [hlo_gt], by linarith only [hhi]⟩))
            · exact False.elim (hy_ne_hi hhi_eq)
            · exact Or.inr ⟨hulast, hhi_gt⟩
        · rintro (⟨_, hlo⟩ | ⟨_, hhi⟩)
          · exact hm.2 (Or.inl (by linarith only [hlo]))
          · exact hm.2 (Or.inr (by linarith only [hhi]))
      · have hu_val : u₁.1 = M₁ - 1 := by omega
        have hu_eq : u₁ = ⟨M₁ - 1, by omega⟩ := Fin.ext hu_val
        rw [hu_eq]
        have hm := pam_nearestIndex_last_iff hM₁ hd₁ hf₁_prog (f₁ ⟨M₁ - 1, by omega⟩ + y)
        constructor
        · intro hne
          by_contra hnot
          push Not at hnot
          have hgt_y : -d₁ / 2 < y := by
            rcases lt_or_eq_of_le (hnot.1 (by dsimp only; omega)) with h | h_eq
            · exact h
            · exact False.elim (hy_ne_lo h_eq.symm)
          exact hne (hm.1 (by linarith only [hgt_y]))
        · rintro (⟨_, hlt⟩ | ⟨hlast, _⟩)
          · exact hm.2 (by linarith only [hlt])
          · exact False.elim (hulast (by simpa [hu_val] using hlast))
  have hterm_eq (u₁ : Fin M₁) :
      ((if nearestIndex (Nat.two_pow_pos η₁) f₁
            ((c₁.power u₁ + c₂.power u₂) * hGain + n -
              hGain * c₂.power (nearestIndex (Nat.two_pow_pos η₂) f₂
                ((c₁.power u₁ + c₂.power u₂) * hGain + n))) ≠ u₁ then (1 : ℝ) else 0) -
       (if nearestIndex (Nat.two_pow_pos η₁) f₁ (f₁ u₁ + n) ≠ u₁ then (1 : ℝ) else 0)) =
      ∑ v₂ ∈ Finset.univ.filter (fun v₂ : Fin M₂ ↦ v₂ ≠ u₂),
        if nearestIndex (Nat.two_pow_pos η₂) f₂ ((c₁.power u₁ + c₂.power u₂) * hGain + n) = v₂
        then
          ((if nearestIndex (Nat.two_pow_pos η₁) f₁
                (f₁ u₁ + (n - ((v₂.1 : ℝ) - (u₂.1 : ℝ)) * d₂)) ≠ u₁
            then (1 : ℝ) else 0) -
           (if nearestIndex (Nat.two_pow_pos η₁) f₁ (f₁ u₁ + n) ≠ u₁ then (1 : ℝ) else 0))
        else 0 := by
    let vstar := nearestIndex (Nat.two_pow_pos η₂) f₂ ((c₁.power u₁ + c₂.power u₂) * hGain + n)
    have hres : (c₁.power u₁ + c₂.power u₂) * hGain + n - hGain * c₂.power vstar =
        f₁ u₁ + (n - ((vstar.1 : ℝ) - (u₂.1 : ℝ)) * d₂) := by
      have hdiff2 : hGain * c₂.power vstar - hGain * c₂.power u₂ =
          ((vstar.1 : ℝ) - (u₂.1 : ℝ)) * d₂ := by
        change f₂ vstar - f₂ u₂ = _; rw [hf₂_prog vstar, hf₂_prog u₂]; ring
      dsimp only [f₁]
      linarith only [hdiff2]
    by_cases hv_eq : vstar = u₂
    · have hzero_lhs : (c₁.power u₁ + c₂.power u₂) * hGain + n - hGain * c₂.power vstar =
          f₁ u₁ + n := by
        rw [hres, hv_eq]; simp
      rw [hzero_lhs, sub_self, Finset.sum_eq_zero]
      intro v₂ hv₂
      have hv_ne : v₂ ≠ u₂ := (Finset.mem_filter.mp hv₂).2
      rw [ite_eq_right (fun h ↦ hv_ne (hv_eq.symm.trans h).symm)]
    · rw [Finset.sum_eq_single vstar]
      · simp [vstar, hres]
      · intro v₂ _ hne
        exact ite_eq_right (fun h ↦ hne h.symm)
      · intro hnot
        exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ vstar, hv_eq⟩))
  have hswap : (∑ u₁ : Fin M₁,
      ((if nearestIndex (Nat.two_pow_pos η₁) f₁
            ((c₁.power u₁ + c₂.power u₂) * hGain + n -
              hGain * c₂.power (nearestIndex (Nat.two_pow_pos η₂) f₂
                ((c₁.power u₁ + c₂.power u₂) * hGain + n))) ≠ u₁ then (1 : ℝ) else 0) -
       (if nearestIndex (Nat.two_pow_pos η₁) f₁ (f₁ u₁ + n) ≠ u₁ then (1 : ℝ) else 0))) =
      ∑ v₂ ∈ Finset.univ.filter (fun v₂ : Fin M₂ ↦ v₂ ≠ u₂),
        ∑ u₁ : Fin M₁,
          if nearestIndex (Nat.two_pow_pos η₂) f₂ ((c₁.power u₁ + c₂.power u₂) * hGain + n) = v₂
          then
            ((if nearestIndex (Nat.two_pow_pos η₁) f₁
                  (f₁ u₁ + (n - ((v₂.1 : ℝ) - (u₂.1 : ℝ)) * d₂)) ≠ u₁
              then (1 : ℝ) else 0) -
             (if nearestIndex (Nat.two_pow_pos η₁) f₁ (f₁ u₁ + n) ≠ u₁ then (1 : ℝ) else 0))
          else 0 := by
    simp_rw [hterm_eq]
    exact Finset.sum_comm
  rw [hswap]
  let g_v₂ : Fin M₂ → ℝ := fun v₂ ↦
    ∑ u₁ : Fin M₁,
      if nearestIndex (Nat.two_pow_pos η₂) f₂ ((c₁.power u₁ + c₂.power u₂) * hGain + n) = v₂
      then
        ((if nearestIndex (Nat.two_pow_pos η₁) f₁
              (f₁ u₁ + (n - ((v₂.1 : ℝ) - (u₂.1 : ℝ)) * d₂)) ≠ u₁
          then (1 : ℝ) else 0) -
         (if nearestIndex (Nat.two_pow_pos η₁) f₁ (f₁ u₁ + n) ≠ u₁ then (1 : ℝ) else 0))
      else 0
  have hsplit_filter : (∑ v₂ ∈ Finset.univ.filter (fun v₂ : Fin M₂ ↦ v₂ ≠ u₂), g_v₂ v₂) =
      (∑ k ∈ Finset.Icc 1 (M₂ - 1 - u₂.1),
        if hk : u₂.1 + k < M₂ then g_v₂ ⟨u₂.1 + k, hk⟩ else 0) +
      (∑ k ∈ Finset.Icc 1 u₂.1,
        if hk : u₂.1 - k < M₂ then g_v₂ ⟨u₂.1 - k, hk⟩ else 0) := by
    let posS : Finset (Fin M₂) := Finset.univ.filter (fun v₂ : Fin M₂ ↦ u₂.1 < v₂.1)
    let negS : Finset (Fin M₂) := Finset.univ.filter (fun v₂ : Fin M₂ ↦ v₂.1 < u₂.1)
    have hdisj : Disjoint posS negS := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have h1 := (Finset.mem_filter.mp hv1).2
      have h2 := (Finset.mem_filter.mp hv2).2
      omega
    have hunion : Finset.univ.filter (fun v₂ : Fin M₂ ↦ v₂ ≠ u₂) = posS ∪ negS := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, posS, negS,
        ne_eq, Fin.ext_iff]
      omega
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_nbij' (fun v ↦ v.1 - u₂.1)
        (fun k ↦ if hk : u₂.1 + k < M₂ then ⟨u₂.1 + k, hk⟩ else u₂)
        (fun v hv ↦ Finset.mem_Icc.mpr (by
          have h := (Finset.mem_filter.mp hv).2; have hv2 := v.2; omega))
        (fun k hk ↦ Finset.mem_filter.mpr (by
          have hk' := Finset.mem_Icc.mp hk
          have hlt : u₂.1 + k < M₂ := by omega
          rw [dite_eq_left hlt]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩))
        (fun v hv ↦ by
          have h := (Finset.mem_filter.mp hv).2
          have hlt : u₂.1 + (v.1 - u₂.1) < M₂ := by have := v.2; omega
          rw [dite_eq_left hlt]; ext; dsimp only; omega)
        (fun k hk ↦ by
          have hk' := Finset.mem_Icc.mp hk
          have hlt : u₂.1 + k < M₂ := by omega
          rw [dite_eq_left hlt]; dsimp only; omega)
        (fun v hv ↦ by
          have h := (Finset.mem_filter.mp hv).2
          have hlt : u₂.1 + (v.1 - u₂.1) < M₂ := by have := v.2; omega
          rw [dite_eq_left hlt]
          have hv_eq : (⟨u₂.1 + (v.1 - u₂.1), hlt⟩ : Fin M₂) = v :=
            Fin.ext (Nat.add_sub_of_le h.le)
          rw [hv_eq])
    · refine Finset.sum_nbij' (fun v ↦ u₂.1 - v.1)
        (fun k ↦ if hk : u₂.1 - k < M₂ then ⟨u₂.1 - k, hk⟩ else u₂)
        (fun v hv ↦ Finset.mem_Icc.mpr (by
          have h := (Finset.mem_filter.mp hv).2; omega))
        (fun k hk ↦ Finset.mem_filter.mpr (by
          have hk' := Finset.mem_Icc.mp hk
          have hlt : u₂.1 - k < M₂ := by omega
          rw [dite_eq_left hlt]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩))
        (fun v hv ↦ by
          have h := (Finset.mem_filter.mp hv).2
          have hlt : u₂.1 - (u₂.1 - v.1) < M₂ := by have := v.2; omega
          rw [dite_eq_left hlt]; ext; dsimp only; omega)
        (fun k hk ↦ by
          have hk' := Finset.mem_Icc.mp hk
          have hlt : u₂.1 - k < M₂ := by omega
          rw [dite_eq_left hlt]; dsimp only; omega)
        (fun v hv ↦ by
          have h := (Finset.mem_filter.mp hv).2
          have hlt : u₂.1 - (u₂.1 - v.1) < M₂ := by have := v.2; omega
          rw [dite_eq_left hlt]
          have hv_eq : (⟨u₂.1 - (u₂.1 - v.1), hlt⟩ : Fin M₂) = v :=
            Fin.ext (Nat.sub_sub_self h.le)
          rw [hv_eq])
  rw [hsplit_filter]
  have hstep_all : ∀ u₁ : Fin M₁, u₁.1 + 1 < M₁ → f₁ u₁ + d₁ ≤ f₁ ⟨M₁ - 1, by omega⟩ := by
    intro u₁ hu1
    rw [hf₁_prog u₁, hs_max]
    have hcast : (u₁.1 : ℝ) + 1 ≤ ((M₁ - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : u₁.1 + 1 ≤ M₁ - 1)
    nlinarith
  have h0_step : f₁ ⟨0, by omega⟩ + d₁ ≤ f₁ ⟨M₁ - 1, by omega⟩ := by rw [hs_max]; nlinarith
  have h12 : (((M₁ - 1 : ℕ) : ℝ)) = ((M₁ - 2 : ℕ) : ℝ) + 1 := by
    have : M₁ - 1 = (M₁ - 2) + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_one]
  have hpos_sum : ∀ k ∈ Finset.Icc 1 (M₂ - 1 - u₂.1),
      (if hk : u₂.1 + k < M₂ then g_v₂ ⟨u₂.1 + k, hk⟩ else 0) =
      (if n ∈ Set.Ioo (((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩)
          (((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩)
        then (1 : ℝ) else 0) -
      ((M₁ - 1 : ℕ) : ℝ) *
        (if n ∈ Set.Ioo ((k : ℝ) * d₂ - d₁ / 2) ((k : ℝ) * d₂ + d₁ / 2)
          then (1 : ℝ) else 0) := by
    intro k hk
    have hk_bounds := Finset.mem_Icc.mp hk
    have hvk : u₂.1 + k < M₂ := by omega
    rw [dite_eq_left hvk]
    let v₂ : Fin M₂ := ⟨u₂.1 + k, hvk⟩
    have hv_diff : (v₂.1 : ℝ) - (u₂.1 : ℝ) = (k : ℝ) := by dsimp only [v₂]; push_cast; ring
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk_bounds.1
    have hpts_k := hmem_pos hk
    have hterm_v₂ (u₁ : Fin M₁) :=
      term_v2_pos_shift hM₁ hk1 hd₁ hd₂ hf₁_0_pos hf₁_lt_half hv_diff
        (by dsimp only [v₂]; omega) ⟨hpts_k.2.2.1, hpts_k.2.2.2⟩ u₁
        ⟨mul_le_mul_of_nonneg_left (c₁.first_le_of_isUniformlySpaced hc₁ u₁) hh.le,
         mul_le_mul_of_nonneg_left (c₁.le_last_of_isUniformlySpaced hc₁ u₁) hh.le⟩
        (hstep_all u₁) h0_step (hv₂_eq_iff u₁ v₂)
        (hpam_err_iff u₁ (n - ((v₂.1 : ℝ) - (u₂.1 : ℝ)) * d₂)
          (fun h ↦ (hmem_u1 u₁ v₂).2.2.2.2.1 (by linarith only [h]))
          (fun h ↦ (hmem_u1 u₁ v₂).2.2.2.2.2 (by linarith only [h])))
        (hpam_err_iff u₁ n (hmem_u1 u₁ v₂).1 (hmem_u1 u₁ v₂).2.1)
    dsimp only [g_v₂]
    rw [Finset.sum_congr rfl fun u₁ _ ↦ hterm_v₂ u₁, sum_fin_three_cases hM₁]
    have hswap_ind := indicator_Ioo_swap
      (P := ((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩)
      (Q := ((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩)
      (R := (k : ℝ) * d₂ - d₁ / 2) (S := (k : ℝ) * d₂ + d₁ / 2) (n := n)
      (by nlinarith) (by nlinarith) (by nlinarith) (by linarith) hpts_k.2.1 hpts_k.2.2.1
    rw [h12]; linarith only [hswap_ind]
  have hneg_sum : ∀ k ∈ Finset.Icc 1 u₂.1,
      (if hk : u₂.1 - k < M₂ then g_v₂ ⟨u₂.1 - k, hk⟩ else 0) =
      (if n ∈ Set.Ioo (-((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩)
          (-((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩)
        then (1 : ℝ) else 0) -
      ((M₁ - 1 : ℕ) : ℝ) *
        (if n ∈ Set.Ioo (-(k : ℝ) * d₂ - d₁ / 2) (-(k : ℝ) * d₂ + d₁ / 2)
          then (1 : ℝ) else 0) := by
    intro k hk
    have hk_bounds := Finset.mem_Icc.mp hk
    have hvk : u₂.1 - k < M₂ := by omega
    rw [dite_eq_left hvk]
    let v₂ : Fin M₂ := ⟨u₂.1 - k, hvk⟩
    have hv_diff : (v₂.1 : ℝ) - (u₂.1 : ℝ) = -(k : ℝ) := by
      dsimp only [v₂]; rw [Nat.cast_sub hk_bounds.2]; ring
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk_bounds.1
    have hpts_k := hmem_neg hk
    have hterm_v₂ (u₁ : Fin M₁) :=
      term_v2_neg_shift hM₁ hk1 hd₁ hd₂ hf₁_0_pos hf₁_lt_half hd₁_lt_half hv_diff
        (by dsimp only [v₂]; omega) ⟨hpts_k.2.2.1, hpts_k.2.2.2⟩ u₁
        ⟨mul_le_mul_of_nonneg_left (c₁.first_le_of_isUniformlySpaced hc₁ u₁) hh.le,
         mul_le_mul_of_nonneg_left (c₁.le_last_of_isUniformlySpaced hc₁ u₁) hh.le⟩
        (hstep_all u₁) h0_step (hv₂_eq_iff u₁ v₂)
        (hpam_err_iff u₁ (n - ((v₂.1 : ℝ) - (u₂.1 : ℝ)) * d₂)
          (fun h ↦ (hmem_u1 u₁ v₂).2.2.2.2.1 (by linarith only [h]))
          (fun h ↦ (hmem_u1 u₁ v₂).2.2.2.2.2 (by linarith only [h])))
        (hpam_err_iff u₁ n (hmem_u1 u₁ v₂).1 (hmem_u1 u₁ v₂).2.1)
    dsimp only [g_v₂]
    rw [Finset.sum_congr rfl fun u₁ _ ↦ hterm_v₂ u₁, sum_fin_three_cases hM₁]
    have hswap_ind := indicator_Ioo_swap
      (P := -(k : ℝ) * d₂ - d₁ / 2) (Q := -(k : ℝ) * d₂ + d₁ / 2)
      (R := -((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩)
      (S := -((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩) (n := n)
      (by linarith) (by nlinarith) (by nlinarith) (by nlinarith) hpts_k.2.2.2 hpts_k.1
    rw [h12]; linarith only [hswap_ind]
  rw [Finset.sum_congr rfl hpos_sum, Finset.sum_congr rfl hneg_sum]

/-- Helper: measurability of `n ↦ nearestIndex hm f (a + n)` since `Fin m` is finite and each
level set is an intersection of half-spaces. -/
private lemma measurable_nearestIndex_affine {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) (a : ℝ) :
    Measurable fun n : ℝ ↦ nearestIndex hm f (a + n) := by
  refine measurable_to_countable' fun t ↦ ?_
  have hpre : (fun n : ℝ ↦ nearestIndex hm f (a + n)) ⁻¹' {t} =
      ⋂ w : Fin m, {n : ℝ | |a + n - f t| ≤ |a + n - f w|} ∩
        (⋂ v : Fin m, if v.1 < t.1
          then {n : ℝ | |a + n - f t| < |a + n - f v|}
          else Set.univ) := by
    ext n
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_inter_iff,
      nearestIndex_eq_iff]
    constructor
    · intro ⟨hmin, hstrict⟩ w
      refine ⟨hmin w, fun v ↦ ?_⟩
      split_ifs with hv
      · exact hstrict v hv
      · exact trivial
    · intro hall
      refine ⟨fun w ↦ (hall w).1, fun v hv ↦ ?_⟩
      have h0 := (hall t).2 v
      rwa [ite_eq_left hv] at h0
  rw [hpre]
  refine MeasurableSet.iInter fun w ↦ ?_
  refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun v ↦ ?_)
  · exact measurableSet_le
      (continuous_abs.measurable.comp ((measurable_const.add measurable_id).sub measurable_const))
      (continuous_abs.measurable.comp ((measurable_const.add measurable_id).sub measurable_const))
  · split_ifs
    · exact measurableSet_lt
        (continuous_abs.measurable.comp
          ((measurable_const.add measurable_id).sub measurable_const))
        (continuous_abs.measurable.comp
          ((measurable_const.add measurable_id).sub measurable_const))
    · exact MeasurableSet.univ

/-- Helper: general two-stage SIC error rate strict lower bound over uniformly spaced PAM
constellations $c_1, c_2$, holding unconditionally for every $\sigma > 0$ under the minimal
constellation separation condition $2 c_1^{\max} < \lambda_2$. -/
private theorem two_stage_sic_ser_gt {η₁ η₂ : ℕ} (hη₁ : 1 ≤ η₁) (hη₂ : 1 ≤ η₂)
    (c₁ : UserConstellation η₁) (c₂ : UserConstellation η₂)
    {lam1 lam2 hGain σ : ℝ} (hc₁ : c₁.IsUniformlySpaced lam1) (hc₂ : c₂.IsUniformlySpaced lam2)
    (hc₁_pos : 0 < c₁.power ⟨0, Nat.two_pow_pos η₁⟩) (hh : 0 < hGain) (hσ : 0 < σ)
    (hsep : 2 * c₁.power ⟨2 ^ η₁ - 1, Nat.sub_lt (Nat.two_pow_pos η₁) Nat.one_pos⟩ < lam2) :
    (1 / ((2 ^ η₁ : ℕ) : ℝ)) *
      ∑ u₁ : Fin (2 ^ η₁),
        (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real
          {n : ℝ | nearestIndex (Nat.two_pow_pos η₁) (fun v₁ ↦ hGain * c₁.power v₁)
            (hGain * c₁.power u₁ + n) ≠ u₁} <
      (1 / ((2 ^ (η₁ + η₂) : ℕ) : ℝ)) *
        ∑ u₁ : Fin (2 ^ η₁), ∑ u₂ : Fin (2 ^ η₂),
          (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real
            {n : ℝ | nearestIndex (Nat.two_pow_pos η₁) (fun v₁ ↦ hGain * c₁.power v₁)
              ((c₁.power u₁ + c₂.power u₂) * hGain + n -
                hGain * c₂.power (nearestIndex (Nat.two_pow_pos η₂) (fun v₂ ↦ hGain * c₂.power v₂)
                  ((c₁.power u₁ + c₂.power u₂) * hGain + n))) ≠ u₁} := by
  let M₁ := 2 ^ η₁
  let M₂ := 2 ^ η₂
  have hM₁ : 2 ≤ M₁ := Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega))
  have hM₂ : 2 ≤ M₂ := Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega))
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h ↦ ne_of_gt (sq_pos_of_pos hσ) (congrArg Subtype.val h)
  let μ := ProbabilityTheory.gaussianReal 0 v
  let d₁ := lam1 * hGain
  let d₂ := lam2 * hGain
  have hd₁ : 0 < d₁ := mul_pos hc₁.1 hh
  have hd₂ : 0 < d₂ := mul_pos hc₂.1 hh
  let f₁ : Fin M₁ → ℝ := fun v₁ ↦ hGain * c₁.power v₁
  let f₂ : Fin M₂ → ℝ := fun v₂ ↦ hGain * c₂.power v₂
  have hf₁_0_pos : 0 < f₁ ⟨0, by omega⟩ := mul_pos hh hc₁_pos
  have hs_max : f₁ ⟨M₁ - 1, by omega⟩ = f₁ ⟨0, by omega⟩ + ((M₁ - 1 : ℕ) : ℝ) * d₁ := by
    dsimp only [f₁, d₁]
    rw [c₁.power_eq_of_isUniformlySpaced hc₁ ⟨M₁ - 1, by omega⟩]
    ring
  have hf₁_lt_half : 2 * f₁ ⟨M₁ - 1, by omega⟩ < d₂ := by dsimp only [f₁, d₂]; nlinarith
  have hd₁_lt_half : d₁ < d₂ / 2 := by
    have : f₁ ⟨0, by omega⟩ + ((M₁ - 1 : ℕ) : ℝ) * d₁ = f₁ ⟨M₁ - 1, by omega⟩ := hs_max.symm
    have h1 : (1 : ℝ) ≤ ((M₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M₁ - 1)
    nlinarith
  have hint_ite : ∀ (p : ℝ → Prop) [DecidablePred p], MeasurableSet {n : ℝ | p n} →
      Integrable (fun n : ℝ ↦ if p n then (1 : ℝ) else 0) μ := by
    intro p _ hp
    have h_eq : (fun n : ℝ ↦ if p n then (1 : ℝ) else 0) = {n : ℝ | p n}.indicator 1 := by
      ext n
      by_cases hn : p n <;> simp [Set.mem_ofPred_eq, hn]
    rw [h_eq]
    exact (integrable_const (1 : ℝ)).indicator hp
  have hreal_ite : ∀ (p : ℝ → Prop) [DecidablePred p], MeasurableSet {n : ℝ | p n} →
      μ.real {n : ℝ | p n} = ∫ n : ℝ, (if p n then (1 : ℝ) else 0) ∂μ := by
    intro p _ hp
    have h_eq : (fun n : ℝ ↦ if p n then (1 : ℝ) else 0) = {n : ℝ | p n}.indicator 1 := by
      ext n
      by_cases hn : p n <;> simp [Set.mem_ofPred_eq, hn]
    rw [h_eq, integral_indicator_one hp]
  have hdiff_per_u2 : ∀ u₂ : Fin M₂,
      0 < ∑ u₁ : Fin M₁,
        (μ.real {n : ℝ | nearestIndex (Nat.two_pow_pos η₁) f₁
            ((c₁.power u₁ + c₂.power u₂) * hGain + n -
              hGain * c₂.power (nearestIndex (Nat.two_pow_pos η₂) f₂
                ((c₁.power u₁ + c₂.power u₂) * hGain + n))) ≠ u₁} -
         μ.real {n : ℝ | nearestIndex (Nat.two_pow_pos η₁) f₁
            (f₁ u₁ + n) ≠ u₁}) := by
    intro u₂
    obtain ⟨B, hB_fin, hB_eq⟩ := indicator_sic_sub_pam_eq hη₁ hη₂ c₁ c₂ hc₁ hc₂ hc₁_pos hh hsep u₂
    have hB_null : μ B = 0 := by
      rw [show μ = ProbabilityTheory.gaussianReal 0 v from rfl,
        ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hv,
        withDensity_apply _ hB_fin.measurableSet,
        setLIntegral_measure_zero B _ (hB_fin.measure_zero volume)]
    have hmeas_sic : ∀ u₁ : Fin M₁, MeasurableSet
        {n : ℝ | nearestIndex (Nat.two_pow_pos η₁) f₁
          ((c₁.power u₁ + c₂.power u₂) * hGain + n -
            hGain * c₂.power (nearestIndex (Nat.two_pow_pos η₂) f₂
              ((c₁.power u₁ + c₂.power u₂) * hGain + n))) ≠ u₁} := by
      intro u₁
      have hm_v2 : Measurable fun n : ℝ ↦
          nearestIndex (Nat.two_pow_pos η₂) f₂ ((c₁.power u₁ + c₂.power u₂) * hGain + n) :=
        measurable_nearestIndex_affine (Nat.two_pow_pos η₂) f₂ ((c₁.power u₁ + c₂.power u₂) * hGain)
      have hm_sub : Measurable fun n : ℝ ↦
          (c₁.power u₁ + c₂.power u₂) * hGain + n -
            hGain * c₂.power (nearestIndex (Nat.two_pow_pos η₂) f₂
              ((c₁.power u₁ + c₂.power u₂) * hGain + n)) :=
        (measurable_const.add measurable_id).sub
          (measurable_const.mul ((measurable_from_top).comp hm_v2))
      have hm_zero : Measurable fun y : ℝ ↦ nearestIndex (Nat.two_pow_pos η₁) f₁ (0 + y) :=
        measurable_nearestIndex_affine (Nat.two_pow_pos η₁) f₁ 0
      have hm_all : Measurable fun n : ℝ ↦
          nearestIndex (Nat.two_pow_pos η₁) f₁
            ((c₁.power u₁ + c₂.power u₂) * hGain + n -
              hGain * c₂.power (nearestIndex (Nat.two_pow_pos η₂) f₂
                ((c₁.power u₁ + c₂.power u₂) * hGain + n))) := by
        have hcomp_eq : (fun n : ℝ ↦ nearestIndex (Nat.two_pow_pos η₁) f₁
              ((c₁.power u₁ + c₂.power u₂) * hGain + n -
                hGain * c₂.power (nearestIndex (Nat.two_pow_pos η₂) f₂
                  ((c₁.power u₁ + c₂.power u₂) * hGain + n)))) =
            (fun y : ℝ ↦ nearestIndex (Nat.two_pow_pos η₁) f₁ (0 + y)) ∘
              (fun n : ℝ ↦ (c₁.power u₁ + c₂.power u₂) * hGain + n -
                hGain * c₂.power (nearestIndex (Nat.two_pow_pos η₂) f₂
                  ((c₁.power u₁ + c₂.power u₂) * hGain + n))) := by
          ext n; simp
        rw [hcomp_eq]
        exact hm_zero.comp hm_sub
      exact (hm_all (measurableSet_singleton u₁)).compl
    have hmeas_pam : ∀ u₁ : Fin M₁, MeasurableSet
        {n : ℝ | nearestIndex (Nat.two_pow_pos η₁) f₁ (f₁ u₁ + n) ≠ u₁} := fun u₁ ↦
      ((measurable_nearestIndex_affine (Nat.two_pow_pos η₁) f₁ (f₁ u₁))
        (measurableSet_singleton u₁)).compl
    have hLHS : ∑ u₁ : Fin M₁,
        (μ.real {n : ℝ | nearestIndex (Nat.two_pow_pos η₁) f₁
            ((c₁.power u₁ + c₂.power u₂) * hGain + n -
              hGain * c₂.power (nearestIndex (Nat.two_pow_pos η₂) f₂
                ((c₁.power u₁ + c₂.power u₂) * hGain + n))) ≠ u₁} -
         μ.real {n : ℝ | nearestIndex (Nat.two_pow_pos η₁) f₁ (f₁ u₁ + n) ≠ u₁}) =
        ∫ n : ℝ, ∑ u₁ : Fin M₁,
          ((if nearestIndex (Nat.two_pow_pos η₁) f₁
                ((c₁.power u₁ + c₂.power u₂) * hGain + n -
                  hGain * c₂.power (nearestIndex (Nat.two_pow_pos η₂) f₂
                    ((c₁.power u₁ + c₂.power u₂) * hGain + n))) ≠ u₁ then (1 : ℝ) else 0) -
           (if nearestIndex (Nat.two_pow_pos η₁) f₁ (f₁ u₁ + n) ≠ u₁ then (1 : ℝ) else 0)) ∂μ := by
      have h_int : ∀ u₁ : Fin M₁, Integrable (fun n : ℝ ↦
          (if nearestIndex (Nat.two_pow_pos η₁) f₁
              ((c₁.power u₁ + c₂.power u₂) * hGain + n -
                hGain * c₂.power (nearestIndex (Nat.two_pow_pos η₂) f₂
                  ((c₁.power u₁ + c₂.power u₂) * hGain + n))) ≠ u₁ then (1 : ℝ) else 0) -
          (if nearestIndex (Nat.two_pow_pos η₁) f₁ (f₁ u₁ + n) ≠ u₁ then (1 : ℝ) else 0)) μ :=
        fun u₁ ↦ (hint_ite _ (hmeas_sic u₁)).sub (hint_ite _ (hmeas_pam u₁))
      have h_term : ∀ u₁ : Fin M₁,
          μ.real {n : ℝ | nearestIndex (Nat.two_pow_pos η₁) f₁
              ((c₁.power u₁ + c₂.power u₂) * hGain + n -
                hGain * c₂.power (nearestIndex (Nat.two_pow_pos η₂) f₂
                  ((c₁.power u₁ + c₂.power u₂) * hGain + n))) ≠ u₁} -
          μ.real {n : ℝ | nearestIndex (Nat.two_pow_pos η₁) f₁ (f₁ u₁ + n) ≠ u₁} =
          ∫ n : ℝ, ((if nearestIndex (Nat.two_pow_pos η₁) f₁
                ((c₁.power u₁ + c₂.power u₂) * hGain + n -
                  hGain * c₂.power (nearestIndex (Nat.two_pow_pos η₂) f₂
                    ((c₁.power u₁ + c₂.power u₂) * hGain + n))) ≠ u₁ then (1 : ℝ) else 0) -
              (if nearestIndex (Nat.two_pow_pos η₁) f₁ (f₁ u₁ + n) ≠ u₁ then (1 : ℝ) else 0))
            ∂μ := fun u₁ ↦ by
        rw [hreal_ite _ (hmeas_sic u₁), hreal_ite _ (hmeas_pam u₁),
          ← integral_sub (hint_ite _ (hmeas_sic u₁)) (hint_ite _ (hmeas_pam u₁))]
      rw [Finset.sum_congr rfl fun u₁ _ ↦ h_term u₁, ← integral_finsetSum _ fun u₁ _ ↦ h_int u₁]
    have hRHS : ∫ n : ℝ,
        ((∑ k ∈ Finset.Icc 1 (M₂ - 1 - u₂.1),
          ((if n ∈ Set.Ioo (((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩)
              (((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩)
            then (1 : ℝ) else 0) -
           ((M₁ - 1 : ℕ) : ℝ) *
             (if n ∈ Set.Ioo ((k : ℝ) * d₂ - d₁ / 2) ((k : ℝ) * d₂ + d₁ / 2)
              then (1 : ℝ) else 0))) +
        (∑ k ∈ Finset.Icc 1 u₂.1,
          ((if n ∈ Set.Ioo (-((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩)
              (-((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩)
            then (1 : ℝ) else 0) -
           ((M₁ - 1 : ℕ) : ℝ) *
             (if n ∈ Set.Ioo (-(k : ℝ) * d₂ - d₁ / 2) (-(k : ℝ) * d₂ + d₁ / 2)
              then (1 : ℝ) else 0)))) ∂μ =
        (∑ k ∈ Finset.Icc 1 (M₂ - 1 - u₂.1),
          (μ.real (Set.Ioo (((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩)
              (((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩)) -
           ((M₁ - 1 : ℕ) : ℝ) *
             μ.real (Set.Ioo ((k : ℝ) * d₂ - d₁ / 2) ((k : ℝ) * d₂ + d₁ / 2)))) +
        (∑ k ∈ Finset.Icc 1 u₂.1,
          (μ.real (Set.Ioo (-((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩)
              (-((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩)) -
           ((M₁ - 1 : ℕ) : ℝ) *
             μ.real (Set.Ioo (-(k : ℝ) * d₂ - d₁ / 2) (-(k : ℝ) * d₂ + d₁ / 2)))) := by
      have hint_diff : ∀ (p q : ℝ → Prop) [DecidablePred p] [DecidablePred q] (c : ℝ),
          MeasurableSet {n : ℝ | p n} → MeasurableSet {n | q n} →
          Integrable (fun n : ℝ ↦
            (if p n then (1 : ℝ) else 0) - c * (if q n then (1 : ℝ) else 0)) μ := by
        intro p q _ _ c hp hq
        exact (hint_ite p hp).sub ((hint_ite q hq).const_mul c)
      have hint_pos : ∀ k ∈ Finset.Icc 1 (M₂ - 1 - u₂.1), Integrable (fun n : ℝ ↦
          (if n ∈ Set.Ioo (((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩)
              (((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩) then (1 : ℝ) else 0) -
          ((M₁ - 1 : ℕ) : ℝ) *
            (if n ∈ Set.Ioo ((k : ℝ) * d₂ - d₁ / 2) ((k : ℝ) * d₂ + d₁ / 2)
              then (1 : ℝ) else 0)) μ := fun k _ ↦
        hint_diff _ _ _ measurableSet_Ioo measurableSet_Ioo
      have hint_neg : ∀ k ∈ Finset.Icc 1 u₂.1, Integrable (fun n : ℝ ↦
          (if n ∈ Set.Ioo (-((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩)
              (-((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩) then (1 : ℝ) else 0) -
          ((M₁ - 1 : ℕ) : ℝ) *
            (if n ∈ Set.Ioo (-(k : ℝ) * d₂ - d₁ / 2) (-(k : ℝ) * d₂ + d₁ / 2)
              then (1 : ℝ) else 0)) μ := fun k _ ↦
        hint_diff _ _ _ measurableSet_Ioo measurableSet_Ioo
      have hsub_int : ∀ (p q : ℝ → Prop) [DecidablePred p] [DecidablePred q] (c : ℝ),
          MeasurableSet {n : ℝ | p n} → MeasurableSet {n : ℝ | q n} →
          ∫ n : ℝ, ((if p n then (1 : ℝ) else 0) - c * (if q n then (1 : ℝ) else 0)) ∂μ =
            μ.real {n : ℝ | p n} - c * μ.real {n : ℝ | q n} := by
        intro p q _ _ c hp hq
        rw [integral_sub (hint_ite p hp) ((hint_ite q hq).const_mul c),
          integral_const_mul, hreal_ite p hp, hreal_ite q hq]
      rw [integral_add (integrable_finsetSum _ hint_pos) (integrable_finsetSum _ hint_neg),
        integral_finsetSum _ hint_pos, integral_finsetSum _ hint_neg]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦
          hsub_int _ _ (((M₁ - 1 : ℕ) : ℝ)) measurableSet_Ioo measurableSet_Ioo
      · refine Finset.sum_congr rfl fun k _ ↦
          hsub_int _ _ (((M₁ - 1 : ℕ) : ℝ)) measurableSet_Ioo measurableSet_Ioo
    have hae : ∀ᵐ n ∂μ,
        (∑ u₁ : Fin M₁,
          ((if nearestIndex (Nat.two_pow_pos η₁) f₁
                ((c₁.power u₁ + c₂.power u₂) * hGain + n -
                  hGain * c₂.power (nearestIndex (Nat.two_pow_pos η₂) f₂
                    ((c₁.power u₁ + c₂.power u₂) * hGain + n))) ≠ u₁ then (1 : ℝ) else 0) -
           (if nearestIndex (Nat.two_pow_pos η₁) f₁ (f₁ u₁ + n) ≠ u₁ then (1 : ℝ) else 0))) =
        (∑ k ∈ Finset.Icc 1 (M₂ - 1 - u₂.1),
          ((if n ∈ Set.Ioo (((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩)
              (((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩) then (1 : ℝ) else 0) -
           ((M₁ - 1 : ℕ) : ℝ) *
             (if n ∈ Set.Ioo ((k : ℝ) * d₂ - d₁ / 2) ((k : ℝ) * d₂ + d₁ / 2)
              then (1 : ℝ) else 0))) +
        (∑ k ∈ Finset.Icc 1 u₂.1,
          ((if n ∈ Set.Ioo (-((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩)
              (-((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩) then (1 : ℝ) else 0) -
           ((M₁ - 1 : ℕ) : ℝ) *
             (if n ∈ Set.Ioo (-(k : ℝ) * d₂ - d₁ / 2) (-(k : ℝ) * d₂ + d₁ / 2)
              then (1 : ℝ) else 0))) := by
      rw [ae_iff]
      exact measure_mono_null (fun n hn ↦ by_contra fun hnB ↦ hn (hB_eq n hnB)) hB_null
    rw [hLHS, integral_congr_ae hae, hRHS]
    have h1_le_M1 : (1 : ℝ) ≤ ((M₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M₁ - 1)
    have hpos_term : ∀ k ∈ Finset.Icc 1 (M₂ - 1 - u₂.1),
        0 < μ.real (Set.Ioo (((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩)
            (((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩)) -
          ((M₁ - 1 : ℕ) : ℝ) *
            μ.real (Set.Ioo ((k : ℝ) * d₂ - d₁ / 2) ((k : ℝ) * d₂ + d₁ / 2)) := by
      intro k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
      refine sub_pos.mpr (gaussianReal_Ioo_gt_mul_of_affine hσ ?_ ?_ ?_ ?_ ?_ ?_)
      · nlinarith
      · rw [hs_max]; nlinarith
      · linarith
      · dsimp only [M₁]; rw [hs_max]; ring
      · nlinarith
      · nlinarith
    have hneg_term : ∀ k ∈ Finset.Icc 1 u₂.1,
        0 < μ.real (Set.Ioo (-((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩)
            (-((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩)) -
          ((M₁ - 1 : ℕ) : ℝ) *
            μ.real (Set.Ioo (-(k : ℝ) * d₂ - d₁ / 2) (-(k : ℝ) * d₂ + d₁ / 2)) := by
      intro k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
      rw [show (-((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩) =
          -(((k : ℝ) - 1 / 2) * d₂ + f₁ ⟨M₁ - 1, by omega⟩) by ring,
        show (-((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩) =
          -(((k : ℝ) - 1 / 2) * d₂ + f₁ ⟨0, by omega⟩) by ring,
        show (-(k : ℝ) * d₂ - d₁ / 2) = -((k : ℝ) * d₂ + d₁ / 2) by ring,
        show (-(k : ℝ) * d₂ + d₁ / 2) = -((k : ℝ) * d₂ - d₁ / 2) by ring,
        gaussianReal_real_Ioo_neg, gaussianReal_real_Ioo_neg]
      refine sub_pos.mpr (gaussianReal_Ioo_gt_mul_of_affine hσ ?_ ?_ ?_ ?_ ?_ ?_)
      · nlinarith
      · rw [hs_max]; nlinarith
      · linarith
      · dsimp only [M₁]; rw [hs_max]; ring
      · have h_lt : f₁ ⟨0, by omega⟩ + d₁ / 2 < f₁ ⟨M₁ - 1, by omega⟩ := by
          rw [hs_max]; nlinarith
        nlinarith
      · nlinarith
    by_cases hu0 : u₂.1 = 0
    · have h1mem : 1 ∈ Finset.Icc 1 (M₂ - 1 - u₂.1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hsum1 : 0 < ∑ k ∈ Finset.Icc 1 (M₂ - 1 - u₂.1),
          (μ.real (Set.Ioo (((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩)
              (((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩)) -
           ((M₁ - 1 : ℕ) : ℝ) *
             μ.real (Set.Ioo ((k : ℝ) * d₂ - d₁ / 2) ((k : ℝ) * d₂ + d₁ / 2))) :=
        Finset.sum_pos' (fun k hk ↦ (hpos_term k hk).le) ⟨1, h1mem, hpos_term 1 h1mem⟩
      have hsum2 : 0 ≤ ∑ k ∈ Finset.Icc 1 u₂.1,
          (μ.real (Set.Ioo (-((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩)
              (-((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩)) -
           ((M₁ - 1 : ℕ) : ℝ) *
             μ.real (Set.Ioo (-(k : ℝ) * d₂ - d₁ / 2) (-(k : ℝ) * d₂ + d₁ / 2))) :=
        Finset.sum_nonneg fun k hk ↦ (hneg_term k hk).le
      linarith
    · have h1mem : 1 ∈ Finset.Icc 1 u₂.1 := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hsum1 : 0 ≤ ∑ k ∈ Finset.Icc 1 (M₂ - 1 - u₂.1),
          (μ.real (Set.Ioo (((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩)
              (((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩)) -
           ((M₁ - 1 : ℕ) : ℝ) *
             μ.real (Set.Ioo ((k : ℝ) * d₂ - d₁ / 2) ((k : ℝ) * d₂ + d₁ / 2))) :=
        Finset.sum_nonneg fun k hk ↦ (hpos_term k hk).le
      have hsum2 : 0 < ∑ k ∈ Finset.Icc 1 u₂.1,
          (μ.real (Set.Ioo (-((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨M₁ - 1, by omega⟩)
              (-((k : ℝ) - 1 / 2) * d₂ - f₁ ⟨0, by omega⟩)) -
           ((M₁ - 1 : ℕ) : ℝ) *
             μ.real (Set.Ioo (-(k : ℝ) * d₂ - d₁ / 2) (-(k : ℝ) * d₂ + d₁ / 2))) :=
        Finset.sum_pos' (fun k hk ↦ (hneg_term k hk).le) ⟨1, h1mem, hneg_term 1 h1mem⟩
      linarith
  have htot : 0 < ∑ u₂ : Fin M₂, ∑ u₁ : Fin M₁,
      (μ.real {n : ℝ | nearestIndex (Nat.two_pow_pos η₁) f₁
          ((c₁.power u₁ + c₂.power u₂) * hGain + n -
            hGain * c₂.power (nearestIndex (Nat.two_pow_pos η₂) f₂
              ((c₁.power u₁ + c₂.power u₂) * hGain + n))) ≠ u₁} -
       μ.real {n : ℝ | nearestIndex (Nat.two_pow_pos η₁) f₁ (f₁ u₁ + n) ≠ u₁}) :=
    Finset.sum_pos (fun u₂ _ ↦ hdiff_per_u2 u₂) Finset.univ_nonempty
  have hlhs_eq : (1 / ((2 ^ η₁ : ℕ) : ℝ)) *
      ∑ u₁ : Fin (2 ^ η₁),
        μ.real {n : ℝ | nearestIndex (Nat.two_pow_pos η₁) f₁ (f₁ u₁ + n) ≠ u₁} =
      (1 / ((2 ^ (η₁ + η₂) : ℕ) : ℝ)) *
        ∑ u₂ : Fin M₂, ∑ u₁ : Fin M₁,
          μ.real {n : ℝ | nearestIndex (Nat.two_pow_pos η₁) f₁ (f₁ u₁ + n) ≠ u₁} := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show (2 ^ (η₁ + η₂) : ℕ) = 2 ^ η₁ * 2 ^ η₂ by rw [pow_add], Nat.cast_mul]
    have h1_ne : ((2 ^ η₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos η₁).ne'
    have h2_ne : ((2 ^ η₂ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos η₂).ne'
    dsimp only [M₁, M₂]
    field_simp [h1_ne, h2_ne]
  have hrhs_eq : ∑ u₁ : Fin M₁, ∑ u₂ : Fin M₂,
      μ.real {n : ℝ | nearestIndex (Nat.two_pow_pos η₁) f₁
          ((c₁.power u₁ + c₂.power u₂) * hGain + n -
            hGain * c₂.power (nearestIndex (Nat.two_pow_pos η₂) f₂
              ((c₁.power u₁ + c₂.power u₂) * hGain + n))) ≠ u₁} =
      ∑ u₂ : Fin M₂, ∑ u₁ : Fin M₁,
        μ.real {n : ℝ | nearestIndex (Nat.two_pow_pos η₁) f₁
            ((c₁.power u₁ + c₂.power u₂) * hGain + n -
              hGain * c₂.power (nearestIndex (Nat.two_pow_pos η₂) f₂
                ((c₁.power u₁ + c₂.power u₂) * hGain + n))) ≠ u₁} :=
    Finset.sum_comm
  have hsub_lt : ∑ u₂ : Fin M₂, ∑ u₁ : Fin M₁,
      μ.real {n : ℝ | nearestIndex (Nat.two_pow_pos η₁) f₁ (f₁ u₁ + n) ≠ u₁} <
      ∑ u₂ : Fin M₂, ∑ u₁ : Fin M₁,
        μ.real {n : ℝ | nearestIndex (Nat.two_pow_pos η₁) f₁
            ((c₁.power u₁ + c₂.power u₂) * hGain + n -
              hGain * c₂.power (nearestIndex (Nat.two_pow_pos η₂) f₂
                ((c₁.power u₁ + c₂.power u₂) * hGain + n))) ≠ u₁} := by
    simp_rw [Finset.sum_sub_distrib] at htot
    linarith
  change (1 / ((2 ^ η₁ : ℕ) : ℝ)) *
      ∑ u₁ : Fin (2 ^ η₁), μ.real {n : ℝ | nearestIndex (Nat.two_pow_pos η₁) f₁ (f₁ u₁ + n) ≠ u₁} <
    (1 / ((2 ^ (η₁ + η₂) : ℕ) : ℝ)) *
      ∑ u₁ : Fin M₁, ∑ u₂ : Fin M₂,
        μ.real {n : ℝ | nearestIndex (Nat.two_pow_pos η₁) f₁
            ((c₁.power u₁ + c₂.power u₂) * hGain + n -
              hGain * c₂.power (nearestIndex (Nat.two_pow_pos η₂) f₂
                ((c₁.power u₁ + c₂.power u₂) * hGain + n))) ≠ u₁}
  rw [hlhs_eq, hrhs_eq]
  exact mul_lt_mul_of_pos_left hsub_lt (by positivity)

/-- **Remark 1 (strict SIC lower-bound inequality for $U_1$)**:
accounting for error propagation from SIC decoding of $U_2$ at $U_1$, the operational SER
`serU1SicOperational` strictly exceeds the zero-error-propagation PAM bound
$2(1 - 2^{-\eta_1})
Q\left(\frac{|\widetilde{P_{1,1}^2} - \widetilde{P_{1,1}^1}| h_{11}}{2\sigma_1}\right)$
for every $\sigma_1 > 0$. -/
theorem remark1_ser_u1_sic_gt {η₁ η₂ η₃ : ℕ} {alloc : MultiCellNomaAllocation η₁ η₂ η₃}
    {ch : TwoCellVlcChannel} {lam1 lam12 lam22 lam3 σ₁ : ℝ}
    (hord : IsOrderedAllocation alloc lam1 lam12 lam22 lam3)
    (hpos : IsPositiveAllocation alloc)
    (hh11 : 0 < ch.h11) (hη₁ : 1 ≤ η₁) (hη₂ : 1 ≤ η₂) (hσ₁ : 0 < σ₁)
    (hsep : 2 * alloc.p11.power ⟨2 ^ η₁ - 1, Nat.sub_lt (Nat.two_pow_pos η₁) Nat.one_pos⟩ < lam12) :
    have h1 : 1 < 2 ^ η₁ := Nat.one_lt_two_pow (by omega)
    pamSerAnalytical η₁
      |alloc.p11.power ⟨1, h1⟩ - alloc.p11.power ⟨0, Nat.two_pow_pos η₁⟩| ch.h11 σ₁ <
      serU1SicOperational alloc ch σ₁ := by
  dsimp only
  rw [← remark1_ser_u1_no_error_prop hord hh11 hη₁ hσ₁]
  exact two_stage_sic_ser_gt hη₁ hη₂ alloc.p11 alloc.p12 hord.1 hord.2.1
    (hpos.1 ⟨0, Nat.two_pow_pos η₁⟩) hh11 hσ₁ hsep

/-- **Remark 1 (strict SIC lower-bound inequality for $U_3$)**:
accounting for error propagation from SIC decoding of $U_2$ at $U_3$, the operational SER
`serU3SicOperational` strictly exceeds the zero-error-propagation PAM bound
$2(1 - 2^{-\eta_3})
Q\left(\frac{|\widetilde{P_{2,3}^2} - \widetilde{P_{2,3}^1}| h_{32}}{2\sigma_3}\right)$
for every $\sigma_3 > 0$. -/
theorem remark1_ser_u3_sic_gt {η₁ η₂ η₃ : ℕ} {alloc : MultiCellNomaAllocation η₁ η₂ η₃}
    {ch : TwoCellVlcChannel} {lam1 lam12 lam22 lam3 σ₃ : ℝ}
    (hord : IsOrderedAllocation alloc lam1 lam12 lam22 lam3)
    (hpos : IsPositiveAllocation alloc)
    (hh32 : 0 < ch.h32) (hη₃ : 1 ≤ η₃) (hη₂ : 1 ≤ η₂) (hσ₃ : 0 < σ₃)
    (hsep : 2 * alloc.p23.power ⟨2 ^ η₃ - 1, Nat.sub_lt (Nat.two_pow_pos η₃) Nat.one_pos⟩ < lam22) :
    have h1 : 1 < 2 ^ η₃ := Nat.one_lt_two_pow (by omega)
    pamSerAnalytical η₃
      |alloc.p23.power ⟨1, h1⟩ - alloc.p23.power ⟨0, Nat.two_pow_pos η₃⟩| ch.h32 σ₃ <
      serU3SicOperational alloc ch σ₃ := by
  dsimp only
  rw [← remark1_ser_u3_no_error_prop hord hh32 hη₃ hσ₃, serU3SicOperational_def,
    serU3NoErrorPropOperational_def, Finset.sum_comm]
  simp_rw [sicDecodeU3_def, sicDecodeU2AtU3_def, rxSignalU3_def, add_comm]
  have hgt := two_stage_sic_ser_gt hη₃ hη₂ alloc.p23 alloc.p22 hord.2.2.2 hord.2.2.1
    (hpos.2.2.2 ⟨0, Nat.two_pow_pos η₃⟩) hh32 hσ₃ hsep
  have hpow : (2 ^ (η₂ + η₃) : ℕ) = 2 ^ (η₃ + η₂) := by rw [Nat.add_comm]
  simpa [hpow, add_comm] using hgt

end Papers.arxiv_2106_06187

end
