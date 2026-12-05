module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Alberto Fernández and Lucía Fernández, "Analytical solution to the radiotherapy fractionation
problem including dose bound constraints", arXiv:2102.08237 (v1),
https://arxiv.org/abs/2102.08237. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2102_08237.Schedules
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Quadratic Box Optimization Engine

This module provides the general convex quadratic box optimization engine for strictly increasing
convex quadratic functions `q(r) = a r + b r^2` (`a, b > 0`) over box-constrained `N`-tuples
`[d_{\min}, d_{\max}]^N`.

## Main declarations

- `Papers.«arxiv-2102.08237».qfun`: strictly increasing convex quadratic function
  `a r + b r^2`.
- `Papers.«arxiv-2102.08237».quad_sum_max_iff`: Cauchy-Schwarz characterization of the unique
  uniform maximizer of `\sum d_i` subject to `\sum q(d_i) = \gamma` on `[d_{\min}, d_{\max}]^N`.
- `Papers.«arxiv-2102.08237».quad_min_ge_canonical`: compactness and two-coordinate shift
  characterization showing that the canonical boundary/three-level schedule achieves the global
  minimum of `\sum d_i` subject to `\gamma \le \sum q(d_i)` on `[d_{\min}, d_{\max}]^N`.

## Source correspondence

- `arXiv:2102.08237v1`, `RadioterapiaFdez3.tex`:
  shared analytical engine underlying Theorem `teo2`, Proposition 2, Theorem `teo2-`, Remark `R2`,
  and Theorem `teo22`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_08237

open scoped BigOperators
section QuadBoxEngine

/-- Strictly increasing convex quadratic function `a r + b r^2`. -/
def qfun (a b r : ℝ) : ℝ := a * r + b * r ^ 2

theorem qfun_def (a b r : ℝ) : qfun a b r = a * r + b * r ^ 2 := rfl

private lemma qfun_strictMonoOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (qfun a b) (Set.Ici 0) := by
  intro x hx y hy hxy
  dsimp [qfun]
  have hsq : x ^ 2 < y ^ 2 := by nlinarith [Set.mem_Ici.mp hx, Set.mem_Ici.mp hy]
  nlinarith

private lemma qfun_continuous (a b : ℝ) : Continuous (qfun a b) := by
  unfold qfun
  fun_prop

private lemma isCompact_box (dMin dMax : ℝ) (N : ℕ) :
    IsCompact {d : Fin N → ℝ | ∀ i, dMin ≤ d i ∧ d i ≤ dMax} := by
  have h : {d : Fin N → ℝ | ∀ i, dMin ≤ d i ∧ d i ≤ dMax} =
      Set.pi Set.univ (fun _ : Fin N ↦ Set.Icc dMin dMax) := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  rw [h]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma isCompact_box_and_le {N : ℕ} (dMin dMax : ℝ) {f : (Fin N → ℝ) → ℝ}
    (hf : Continuous f) (γ : ℝ) :
    IsCompact {d : Fin N → ℝ | f d ≤ γ ∧ ∀ i, dMin ≤ d i ∧ d i ≤ dMax} := by
  have h : {d : Fin N → ℝ | f d ≤ γ ∧ ∀ i, dMin ≤ d i ∧ d i ≤ dMax} =
      {d : Fin N → ℝ | ∀ i, dMin ≤ d i ∧ d i ≤ dMax} ∩ f ⁻¹' Set.Iic γ := by
    ext d; simp [and_comm]
  rw [h]
  exact (isCompact_box dMin dMax N).inter_right (isClosed_Iic.preimage hf)

private lemma isCompact_box_and_ge {N : ℕ} (dMin dMax : ℝ) {f : (Fin N → ℝ) → ℝ}
    (hf : Continuous f) (γ : ℝ) :
    IsCompact {d : Fin N → ℝ | γ ≤ f d ∧ ∀ i, dMin ≤ d i ∧ d i ≤ dMax} := by
  have h : {d : Fin N → ℝ | γ ≤ f d ∧ ∀ i, dMin ≤ d i ∧ d i ≤ dMax} =
      {d : Fin N → ℝ | ∀ i, dMin ≤ d i ∧ d i ≤ dMax} ∩ f ⁻¹' Set.Ici γ := by
    ext d; simp [and_comm]
  rw [h]
  exact (isCompact_box dMin dMax N).inter_right (isClosed_Ici.preimage hf)

private lemma sq_sum_le_card_mul_sum_sq {N : ℕ} (d : Fin N → ℝ) :
    (∑ i, d i) ^ 2 ≤ N * ∑ i, (d i) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set c : ℝ := (∑ i, d i) / N
  have hnn : 0 ≤ ∑ j : Fin N, (d j - c) ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hexp : ∑ j : Fin N, (d j - c) ^ 2 =
      (∑ j, (d j) ^ 2) - 2 * c * (∑ j, d j) + N * c ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul : ∑ j : Fin N, 2 * d j * c = 2 * c * ∑ j : Fin N, d j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul]
  rw [hexp] at hnn
  have hc : c * N = ∑ j, d j := div_mul_cancel₀ _ hNpos.ne'
  have hmul_nn : 0 ≤ (N : ℝ) * ((∑ j, (d j) ^ 2) - 2 * c * (∑ j, d j) + N * c ^ 2) :=
    mul_nonneg hNpos.le hnn
  have heq : (N : ℝ) * ((∑ j, (d j) ^ 2) - 2 * c * (∑ j, d j) + N * c ^ 2) =
      (N * ∑ j, (d j) ^ 2) - (∑ j, d j) ^ 2 := by
    calc (N : ℝ) * ((∑ j, (d j) ^ 2) - 2 * c * (∑ j, d j) + N * c ^ 2)
        = (N * ∑ j, (d j) ^ 2) - 2 * (c * N) * (∑ j, d j) + (c * N) ^ 2 := by ring
      _ = (N * ∑ j, (d j) ^ 2) - (∑ j, d j) ^ 2 := by rw [hc]; ring
  linarith

private lemma eq_const_of_sq_sum_eq {N : ℕ} (hN : 0 < N) (d : Fin N → ℝ)
    (heq : (∑ i, d i) ^ 2 = N * ∑ i, (d i) ^ 2) :
    ∃ c : ℝ, d = fun _ ↦ c := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set c : ℝ := (∑ i, d i) / N
  refine ⟨c, funext fun i ↦ ?_⟩
  have hsum_sq : ∑ j : Fin N, (d j - c) ^ 2 = 0 := by
    have hexp : ∑ j : Fin N, (d j - c) ^ 2 =
        (∑ j, (d j) ^ 2) - 2 * c * (∑ j, d j) + N * c ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmul : ∑ j : Fin N, 2 * d j * c = 2 * c * ∑ j : Fin N, d j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmul]
    rw [hexp]
    have hc : c * N = ∑ j, d j := div_mul_cancel₀ _ hNpos.ne'
    have hmul_zero : (N : ℝ) * ((∑ j, (d j) ^ 2) - 2 * c * (∑ j, d j) + N * c ^ 2) = 0 := by
      have : (N : ℝ) * ((∑ j, (d j) ^ 2) - 2 * c * (∑ j, d j) + N * c ^ 2) =
          (N * ∑ j, (d j) ^ 2) - 2 * (c * N) * (∑ j, d j) + (c * N) ^ 2 := by ring
      rw [this, hc, ← heq]; ring
    exact (mul_eq_zero.mp hmul_zero).resolve_left hNpos.ne'
  have hzero : (d i - c) ^ 2 = 0 := by
    have hle := Finset.single_le_sum (f := fun j : Fin N ↦ (d j - c) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    linarith [sq_nonneg (d i - c)]
  linarith [sq_eq_zero_iff.mp hzero]

/-- Cauchy-Schwarz characterization of the unique maximizer of `\sum d_i` subject to
`\sum (a d_i + b d_i^2) = \gamma` on `[d_{\min}, d_{\max}]^N`. -/
theorem quad_sum_max_iff {a b dMin dMax γ r0 : ℝ} {N : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hdMin : 0 ≤ dMin) (hN : 0 < N)
    (hr0_mem : dMin ≤ r0 ∧ r0 ≤ dMax) (hr0_eq : (N : ℝ) * qfun a b r0 = γ)
    (d : Fin N → ℝ) :
    ((∑ i, qfun a b (d i) = γ ∧ ∀ i, dMin ≤ d i ∧ d i ≤ dMax) ∧
        ∀ d' : Fin N → ℝ, (∑ i, qfun a b (d' i) = γ ∧ ∀ i, dMin ≤ d' i ∧ d' i ≤ dMax) →
          ∑ i, d' i ≤ ∑ i, d i) ↔
      d = fun _ ↦ r0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hconst_feas : (∑ _ : Fin N, qfun a b r0 = γ) ∧ ∀ _ : Fin N, dMin ≤ r0 ∧ r0 ≤ dMax := by
    refine ⟨?_, fun _ ↦ hr0_mem⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hr0_eq]
  have hsum_le : ∀ d' : Fin N → ℝ,
      ∑ i, qfun a b (d' i) = γ → (∀ i, 0 ≤ d' i) → ∑ i, d' i ≤ N * r0 := by
    intro d' hEq hnn
    have hcs := sq_sum_le_card_mul_sum_sq d'
    have hS : 0 ≤ ∑ i, d' i := Finset.sum_nonneg fun i _ ↦ hnn i
    have hr0_nn : 0 ≤ r0 := le_trans hdMin hr0_mem.1
    have hq_exp : ∑ i, qfun a b (d' i) = a * (∑ i, d' i) + b * (∑ i, (d' i) ^ 2) := by
      simp [qfun, Finset.sum_add_distrib, Finset.mul_sum]
    have hineq : a * (∑ i, d' i) + (b / N) * (∑ i, d' i) ^ 2 ≤
        a * (N * r0) + (b / N) * (N * r0) ^ 2 := by
      have h1 : (b / N) * (∑ i, d' i) ^ 2 ≤ b * (∑ i, (d' i) ^ 2) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hNpos]
        nlinarith
      have h2 : a * (N * r0) + (b / N) * (N * r0) ^ 2 = (N : ℝ) * qfun a b r0 := by
        dsimp [qfun]
        field_simp
      linarith [hEq, hq_exp, hr0_eq]
    by_contra hgt
    push Not at hgt
    have hsq : (N * r0) ^ 2 < (∑ i, d' i) ^ 2 := by nlinarith [mul_nonneg hNpos.le hr0_nn]
    have hbn : 0 < b / N := div_pos hb hNpos
    nlinarith
  constructor
  · rintro ⟨⟨hdEq, hdBox⟩, hdMax⟩
    have hle1 : ∑ i, d i ≤ N * r0 := hsum_le d hdEq fun i ↦ le_trans hdMin (hdBox i).1
    have hle2 : N * r0 ≤ ∑ i, d i := by
      have h := hdMax (fun _ ↦ r0) hconst_feas
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
    have hsumEq : ∑ i, d i = N * r0 := le_antisymm hle1 hle2
    have hq_exp : ∑ i, qfun a b (d i) = a * (∑ i, d i) + b * (∑ i, (d i) ^ 2) := by
      simp [qfun, Finset.sum_add_distrib, Finset.mul_sum]
    have hsqEq : (∑ i, d i) ^ 2 = N * ∑ i, (d i) ^ 2 := by
      have h2 : a * (N * r0) + b * (N * r0 ^ 2) = γ := by
        have := hr0_eq; dsimp [qfun] at this; linarith
      have hsumSqEq : ∑ i, (d i) ^ 2 = N * r0 ^ 2 := by
        have : b * ∑ i, (d i) ^ 2 = b * (N * r0 ^ 2) := by
          have := hdEq; rw [hq_exp, hsumEq] at this; linarith
        exact mul_left_cancel₀ hb.ne' this
      rw [hsumEq, hsumSqEq]
      ring
    rcases eq_const_of_sq_sum_eq hN d hsqEq with ⟨c, rfl⟩
    have hc : N * c = N * r0 := by
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsumEq
    have hcr : c = r0 := mul_left_cancel₀ hNpos.ne' hc
    subst hcr
    rfl
  · rintro rfl
    refine ⟨hconst_feas, fun d' ⟨hEq, hBox⟩ ↦ ?_⟩
    have h := hsum_le d' hEq fun i ↦ le_trans hdMin (hBox i).1
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

/-- Strict convexity two-coordinate shift: pushing two doses apart preserves their sum and
strictly increases `\sum (a d_k + b d_k^2)`. -/
private lemma quad_shift_strict_increase {a b : ℝ} (hb : 0 < b) {N : ℕ} (d : Fin N → ℝ)
    {i j : Fin N} (hij : i ≠ j) (hle : d i ≤ d j) {ε : ℝ} (hε : 0 < ε) :
    let d' : Fin N → ℝ := Function.update (Function.update d i (d i - ε)) j (d j + ε)
    ∑ k, d' k = ∑ k, d k ∧ ∑ k, qfun a b (d k) < ∑ k, qfun a b (d' k) := by
  classical
  intro d'
  have hsum_d' : ∑ k, d' k = ∑ k, d k := by
    have h1 : ∑ k, Function.update (Function.update d i (d i - ε)) j (d j + ε) k =
        (∑ k, Function.update d i (d i - ε) k) - Function.update d i (d i - ε) j +
          (d j + ε) := by
      rw [Finset.sum_update_of_mem (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
      ring
    have h2 : ∑ k, Function.update d i (d i - ε) k = (∑ k, d k) - d i + (d i - ε) := by
      rw [Finset.sum_update_of_mem (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
      ring
    rw [show d' = Function.update (Function.update d i (d i - ε)) j (d j + ε) from rfl, h1, h2,
      Function.update_of_ne hij.symm]
    ring
  have hsum_q : ∑ k, qfun a b (d' k) =
      (∑ k, qfun a b (d k)) - qfun a b (d i) - qfun a b (d j) +
        qfun a b (d i - ε) + qfun a b (d j + ε) := by
    have hstep1 : ∑ k, qfun a b (d' k) =
        (∑ k, qfun a b (Function.update d i (d i - ε) k)) -
          qfun a b (Function.update d i (d i - ε) j) + qfun a b (d j + ε) := by
      have hupd : (fun k ↦ qfun a b (d' k)) =
          Function.update (fun k ↦ qfun a b (Function.update d i (d i - ε) k)) j
            (qfun a b (d j + ε)) := by
        ext k; by_cases hk : k = j <;> simp [d', hk]
      rw [hupd, Finset.sum_update_of_mem (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
      ring
    have hstep2 : ∑ k, qfun a b (Function.update d i (d i - ε) k) =
        (∑ k, qfun a b (d k)) - qfun a b (d i) + qfun a b (d i - ε) := by
      have hupd : (fun k ↦ qfun a b (Function.update d i (d i - ε) k)) =
          Function.update (fun k ↦ qfun a b (d k)) i (qfun a b (d i - ε)) := by
        ext k; by_cases hk : k = i <;> simp [hk]
      rw [hupd, Finset.sum_update_of_mem (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
      ring
    rw [hstep1, hstep2, Function.update_of_ne hij.symm]
    ring
  refine ⟨hsum_d', ?_⟩
  rw [hsum_q]
  have hdiff : qfun a b (d i - ε) + qfun a b (d j + ε) - qfun a b (d i) - qfun a b (d j) =
      2 * b * ε * (d j - d i + ε) := by
    dsimp [qfun]; ring
  have hpos : 0 < 2 * b * ε * (d j - d i + ε) := by
    have h1 : 0 < 2 * b * ε := by positivity
    have h2 : 0 < d j - d i + ε := by linarith
    exact mul_pos h1 h2
  linarith

/-- Any minimizer of `\sum d_k` over `{d \in [d_{\min}, d_{\max}]^N : \sum q(d_k) \ge \gamma}`
achieves exact equality `\sum q(d_k) = \gamma` and has at most one coordinate strictly inside
`(d_{\min}, d_{\max})`. -/
private lemma quad_min_ge_structure {a b dMin dMax γ : ℝ} {N : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hdMin : 0 ≤ dMin) (hMinMax : dMin < dMax)
    (hmin_γ : (N : ℝ) * qfun a b dMin ≤ γ)
    {d : Fin N → ℝ}
    (hdBox : ∀ i, dMin ≤ d i ∧ d i ≤ dMax)
    (hdGe : γ ≤ ∑ i, qfun a b (d i))
    (hdMin_opt : ∀ d' : Fin N → ℝ,
      (γ ≤ ∑ i, qfun a b (d' i) ∧ ∀ i, dMin ≤ d' i ∧ d' i ≤ dMax) → ∑ i, d i ≤ ∑ i, d' i) :
    (∑ i, qfun a b (d i) = γ) ∧
      ∀ i j : Fin N, i ≠ j → dMin < d i → d i < dMax → dMin < d j → d j < dMax → False := by
  classical
  have hqMono := qfun_strictMonoOn ha hb
  have hEq : ∑ i, qfun a b (d i) = γ := by
    by_contra hne
    have hgt : γ < ∑ i, qfun a b (d i) := lt_of_le_of_ne hdGe (Ne.symm hne)
    have hex : ∃ j : Fin N, dMin < d j := by
      by_contra hall
      push Not at hall
      have halleq : ∀ j : Fin N, d j = dMin := fun j ↦ le_antisymm (hall j) (hdBox j).1
      have hsum : ∑ j, qfun a b (d j) = (N : ℝ) * qfun a b dMin := by
        simp [halleq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    rcases hex with ⟨j, hj⟩
    set δ := (∑ k, qfun a b (d k)) - γ
    have hδ : 0 < δ := sub_pos.mpr hgt
    set M := a + 2 * b * dMax
    have hM : 0 < M := by
      have : 0 < dMax := lt_of_le_of_lt hdMin hMinMax
      positivity
    set ε := min ((d j - dMin) / 2) (δ / (2 * M))
    have hε : 0 < ε := lt_min (by linarith) (div_pos hδ (by linarith))
    have hε_le1 : ε ≤ d j - dMin := by
      have := min_le_left ((d j - dMin) / 2) (δ / (2 * M))
      linarith
    have hε_le2 : ε * M ≤ δ / 2 := by
      have h1 : ε ≤ δ / (2 * M) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 hM.le
      have h3 : δ / (2 * M) * M = δ / 2 := by field_simp
      linarith
    set d' : Fin N → ℝ := Function.update d j (d j - ε)
    have hd'Box : ∀ k, dMin ≤ d' k ∧ d' k ≤ dMax := by
      intro k
      by_cases hk : k = j
      · subst hk
        simp only [d', Function.update_self]
        exact ⟨by linarith, by linarith [(hdBox k).2]⟩
      · simp only [d', Function.update_of_ne hk]
        exact hdBox k
    have hq_diff : qfun a b (d j) - qfun a b (d j - ε) ≤ ε * M := by
      have : qfun a b (d j) - qfun a b (d j - ε) = ε * (a + b * (2 * d j - ε)) := by
        dsimp [qfun]; ring
      rw [this]
      have hle : a + b * (2 * d j - ε) ≤ M := by
        dsimp [M]
        nlinarith [(hdBox j).2]
      exact mul_le_mul_of_nonneg_left hle hε.le
    have hd'Ge : γ ≤ ∑ k, qfun a b (d' k) := by
      have hupd : (fun k ↦ qfun a b (d' k)) =
          Function.update (fun k ↦ qfun a b (d k)) j (qfun a b (d j - ε)) := by
        ext k
        by_cases hk : k = j
        · subst hk; simp [d']
        · simp [d', hk]
      have hsum_q : ∑ k, qfun a b (d' k) =
          (∑ k, qfun a b (d k)) - qfun a b (d j) + qfun a b (d j - ε) := by
        rw [hupd, Finset.sum_update_of_mem (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
        ring
      linarith
    have hsum_lt : ∑ k, d' k < ∑ k, d k := by
      have hsum_d : ∑ k, d' k = (∑ k, d k) - d j + (d j - ε) := by
        rw [show d' = Function.update d j (d j - ε) from rfl,
          Finset.sum_update_of_mem (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
        ring
      linarith
    have hopt := hdMin_opt d' ⟨hd'Ge, hd'Box⟩
    linarith
  refine ⟨hEq, ?_⟩
  intro i j hij hi_lo hi_hi hj_lo hj_hi
  suffices h : ∀ u v : Fin N, u ≠ v → d u ≤ d v →
      dMin < d u → d u < dMax → dMin < d v → d v < dMax → False by
    rcases le_total (d i) (d j) with hle | hle
    · exact h i j hij hle hi_lo hi_hi hj_lo hj_hi
    · exact h j i hij.symm hle hj_lo hj_hi hi_lo hi_hi
  intro u v huv huv_le hu_lo hu_hi hv_lo hv_hi
  set ε := min (d u - dMin) (dMax - d v)
  have hε : 0 < ε := lt_min (sub_pos.mpr hu_lo) (sub_pos.mpr hv_hi)
  set d1 : Fin N → ℝ := Function.update (Function.update d u (d u - ε)) v (d v + ε)
  have hshift := quad_shift_strict_increase (a := a) hb d huv huv_le hε
  have hd1_sum : ∑ k, d1 k = ∑ k, d k := hshift.1
  have hd1_qgt : γ < ∑ k, qfun a b (d1 k) := hEq ▸ hshift.2
  have hd1Box : ∀ k, dMin ≤ d1 k ∧ d1 k ≤ dMax := by
    intro k
    by_cases hkv : k = v
    · subst hkv
      simp only [d1, Function.update_self]
      have hεv : ε ≤ dMax - d k := min_le_right _ _
      exact ⟨by linarith [hv_lo], by linarith⟩
    · by_cases hku : k = u
      · subst hku
        simp only [d1, Function.update_of_ne hkv, Function.update_self]
        have hεu : ε ≤ d k - dMin := min_le_left _ _
        exact ⟨by linarith, by linarith [hu_hi]⟩
      · simp only [d1, Function.update_of_ne hkv, Function.update_of_ne hku]
        exact hdBox k
  -- Now d1 is feasible with strictly inactive constraint, so reducing v strictly lowers the sum.
  have hv1_gt : dMin < d1 v := by
    simp only [d1, Function.update_self]
    linarith [hv_lo]
  set δ := (∑ k, qfun a b (d1 k)) - γ
  have hδ : 0 < δ := sub_pos.mpr hd1_qgt
  set M := a + 2 * b * dMax
  have hM : 0 < M := by
    have : 0 < dMax := lt_of_le_of_lt hdMin hMinMax
    positivity
  set η := min ((d1 v - dMin) / 2) (δ / (2 * M))
  have hη : 0 < η := lt_min (by linarith) (div_pos hδ (by linarith))
  have hη_le1 : η ≤ d1 v - dMin := by
    have := min_le_left ((d1 v - dMin) / 2) (δ / (2 * M))
    linarith
  have hη_le2 : η * M ≤ δ / 2 := by
    have h1 : η ≤ δ / (2 * M) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hM.le
    have h3 : δ / (2 * M) * M = δ / 2 := by field_simp
    linarith
  set d2 : Fin N → ℝ := Function.update d1 v (d1 v - η)
  have hd2Box : ∀ k, dMin ≤ d2 k ∧ d2 k ≤ dMax := by
    intro k
    by_cases hk : k = v
    · subst hk
      simp only [d2, Function.update_self]
      exact ⟨by linarith, by linarith [(hd1Box k).2]⟩
    · simp only [d2, Function.update_of_ne hk]
      exact hd1Box k
  have hq_diff : qfun a b (d1 v) - qfun a b (d1 v - η) ≤ η * M := by
    have : qfun a b (d1 v) - qfun a b (d1 v - η) = η * (a + b * (2 * d1 v - η)) := by
      dsimp [qfun]; ring
    rw [this]
    have hle : a + b * (2 * d1 v - η) ≤ M := by
      dsimp [M]
      nlinarith [(hd1Box v).2]
    exact mul_le_mul_of_nonneg_left hle hη.le
  have hd2Ge : γ ≤ ∑ k, qfun a b (d2 k) := by
    have hupd : (fun k ↦ qfun a b (d2 k)) =
        Function.update (fun k ↦ qfun a b (d1 k)) v (qfun a b (d1 v - η)) := by
      ext k
      by_cases hk : k = v
      · subst hk; simp [d2]
      · simp [d2, hk]
    have hsum_q : ∑ k, qfun a b (d2 k) =
        (∑ k, qfun a b (d1 k)) - qfun a b (d1 v) + qfun a b (d1 v - η) := by
      rw [hupd, Finset.sum_update_of_mem (Finset.mem_univ v),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ v), Finset.sdiff_singleton_eq_erase]
      ring
    linarith
  have hsum_lt : ∑ k, d2 k < ∑ k, d k := by
    have hsum_d : ∑ k, d2 k = (∑ k, d1 k) - d1 v + (d1 v - η) := by
      rw [show d2 = Function.update d1 v (d1 v - η) from rfl,
        Finset.sum_update_of_mem (Finset.mem_univ v),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ v), Finset.sdiff_singleton_eq_erase]
      ring
    linarith
  have hopt := hdMin_opt d2 ⟨hd2Ge, hd2Box⟩
  linarith

private lemma quad_boundary_sum_of_no_interior {a b dMin dMax γ : ℝ} {N : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hdMin : 0 ≤ dMin) (hMinMax : dMin < dMax)
    {d : Fin N → ℝ}
    (hdEq : ∑ i, qfun a b (d i) = γ)
    (hno : ∀ i : Fin N, d i = dMin ∨ d i = dMax) :
    let K := (Finset.univ.filter fun i : Fin N ↦ d i = dMin).card
    (K : ℝ) = (N * qfun a b dMax - γ) / (qfun a b dMax - qfun a b dMin) ∧
      ∑ i, d i = K * dMin + (N - K : ℕ) * dMax := by
  classical
  have hqMono := qfun_strictMonoOn ha hb
  have hqLt : qfun a b dMin < qfun a b dMax :=
    hqMono hdMin (le_trans hdMin hMinMax.le) hMinMax
  have hΔ : 0 < qfun a b dMax - qfun a b dMin := sub_pos.mpr hqLt
  set Smin := Finset.univ.filter (fun i : Fin N ↦ d i = dMin)
  set Smax := Finset.univ.filter (fun i : Fin N ↦ ¬ d i = dMin)
  have hK_le : Smin.card ≤ N := by
    simpa using Finset.card_le_univ Smin
  have hSmax_card : Smax.card = N - Smin.card := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun i : Fin N ↦ d i = dMin)
    simp only [Smin, Smax, Finset.card_univ, Fintype.card_fin] at h ⊢
    omega
  have hSmax_val : ∀ i ∈ Smax, d i = dMax := by
    intro i hi
    have hne : d i ≠ dMin := (Finset.mem_filter.mp hi).2
    exact (hno i).resolve_left hne
  have hsum_f : ∀ f : ℝ → ℝ, ∑ i, f (d i) = Smin.card * f dMin + (N - Smin.card : ℕ) * f dMax := by
    intro f
    have hpart := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun i : Fin N ↦ d i = dMin) (f := fun i ↦ f (d i))).symm
    rw [hpart]
    have h1 : ∑ i ∈ Smin, f (d i) = Smin.card * f dMin := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
        Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ Smax, f (d i) = (N - Smin.card : ℕ) * f dMax := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [hSmax_val i hi],
        Finset.sum_const, hSmax_card, nsmul_eq_mul]
    rw [h1, h2]
  have hqSum := hsum_f (qfun a b)
  rw [hdEq, Nat.cast_sub hK_le] at hqSum
  refine ⟨?_, hsum_f id⟩
  rw [eq_div_iff hΔ.ne']
  linarith

private lemma quad_boundary_sum_of_one_interior {a b dMin dMax γ : ℝ} {N : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hdMin : 0 ≤ dMin) (hMinMax : dMin < dMax)
    {d : Fin N → ℝ}
    (hdEq : ∑ i, qfun a b (d i) = γ)
    {j0 : Fin N} (hj0_lo : dMin < d j0) (hj0_hi : d j0 < dMax)
    (hother : ∀ i : Fin N, i ≠ j0 → d i = dMin ∨ d i = dMax) :
    let ratio := (N * qfun a b dMax - γ) / (qfun a b dMax - qfun a b dMin)
    let K := (Finset.univ.filter fun i : Fin N ↦ d i = dMin).card
    (¬ ∃ k : ℕ, (k : ℝ) = ratio) ∧ K = ⌊ratio⌋₊ ∧ K < N ∧
      qfun a b (d j0) = γ - K * qfun a b dMin - (N - K - 1 : ℕ) * qfun a b dMax ∧
      ∑ i, d i = K * dMin + d j0 + (N - K - 1 : ℕ) * dMax := by
  classical
  have hqMono := qfun_strictMonoOn ha hb
  have hqLt : qfun a b dMin < qfun a b dMax :=
    hqMono hdMin (le_trans hdMin hMinMax.le) hMinMax
  have hΔ : 0 < qfun a b dMax - qfun a b dMin := sub_pos.mpr hqLt
  have hj0_qlo : qfun a b dMin < qfun a b (d j0) :=
    hqMono hdMin (le_trans hdMin hj0_lo.le) hj0_lo
  have hj0_qhi : qfun a b (d j0) < qfun a b dMax :=
    hqMono (le_trans hdMin hj0_lo.le) (le_trans hdMin hMinMax.le) hj0_hi
  set Smin := Finset.univ.filter (fun i : Fin N ↦ d i = dMin)
  set Smax := Finset.univ.filter (fun i : Fin N ↦ d i = dMax)
  have hj0_not_min : j0 ∉ Smin := by simp [Smin, hj0_lo.ne']
  have hj0_not_max : j0 ∉ Smax := by simp [Smax, hj0_hi.ne]
  have hdisj_min_max : Disjoint Smin Smax := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Smin, Smax, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    linarith
  have hpart_univ : Finset.univ = insert j0 (Smin ∪ Smax) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Smin, Smax,
      Finset.mem_filter, true_and, true_iff]
    by_cases h : i = j0
    · exact Or.inl h
    · exact Or.inr (hother i h)
  have hcard_univ := congrArg Finset.card hpart_univ
  rw [Finset.card_univ, Fintype.card_fin,
    Finset.card_insert_of_notMem (by simp [hj0_not_min, hj0_not_max]),
    Finset.card_union_of_disjoint hdisj_min_max] at hcard_univ
  have hKN : Smin.card < N := by omega
  have hSmax_card : Smax.card = N - Smin.card - 1 := by omega
  have hsum_f : ∀ f : ℝ → ℝ,
      ∑ i, f (d i) = Smin.card * f dMin + f (d j0) + (N - Smin.card - 1 : ℕ) * f dMax := by
    intro f
    have h1 : ∑ i : Fin N, f (d i) = ∑ i ∈ insert j0 (Smin ∪ Smax), f (d i) := by
      rw [← hpart_univ]
    rw [h1, Finset.sum_insert (by simp [hj0_not_min, hj0_not_max]),
      Finset.sum_union hdisj_min_max]
    have hmin_sum : ∑ i ∈ Smin, f (d i) = Smin.card * f dMin := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
        Finset.sum_const, nsmul_eq_mul]
    have hmax_sum : ∑ i ∈ Smax, f (d i) = (N - Smin.card - 1 : ℕ) * f dMax := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
        Finset.sum_const, hSmax_card, nsmul_eq_mul]
    rw [hmin_sum, hmax_sum]
    ring
  have hqSum := hsum_f (qfun a b)
  rw [hdEq] at hqSum
  have hsub : ((N - Smin.card - 1 : ℕ) : ℝ) = (N : ℝ) - Smin.card - 1 := by
    rw [Nat.cast_sub (Nat.le_sub_of_add_le' (by omega)), Nat.cast_sub hKN.le, Nat.cast_one]
  set ratio := (N * qfun a b dMax - γ) / (qfun a b dMax - qfun a b dMin)
  have hratio_gt : (Smin.card : ℝ) < ratio := by
    rw [lt_div_iff₀ hΔ]
    have hq' := hqSum
    rw [hsub] at hq'
    linarith
  have hratio_lt : ratio < (Smin.card : ℝ) + 1 := by
    rw [div_lt_iff₀ hΔ]
    have hq' := hqSum
    rw [hsub] at hq'
    linarith
  have hnot_nat : ¬ ∃ k : ℕ, (k : ℝ) = ratio := by
    rintro ⟨k, hk⟩
    have h1 : Smin.card < k := by exact_mod_cast hk.symm ▸ hratio_gt
    have h2 : k < Smin.card + 1 := by exact_mod_cast hk ▸ hratio_lt
    omega
  have hfl : Smin.card = ⌊ratio⌋₊ :=
    (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hratio_gt.le)).mpr
      ⟨hratio_gt.le, hratio_lt⟩ |>.symm
  refine ⟨hnot_nat, hfl, hKN, ?_, hsum_f id⟩
  linarith

/-- Core minimization theorem for `\sum d_i` over
`{d \in [d_{\min}, d_{\max}]^N : \sum q(d_i) \ge \gamma}`: the canonical boundary/three-level
schedule achieves the global minimum over the inequality-relaxed feasible set (and hence also over
the equality set). -/
theorem quad_min_ge_canonical {a b dMin dMax γ : ℝ} {N : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hdMin : 0 ≤ dMin) (hMinMax : dMin < dMax)
    (hmin_γ : (N : ℝ) * qfun a b dMin ≤ γ)
    {dCan : Fin N → ℝ}
    (hCan_eq : ∑ i, qfun a b (dCan i) = γ)
    (hCan_box : ∀ i, dMin ≤ dCan i ∧ dCan i ≤ dMax)
    (hCan_sum_int : ∀ K : ℕ,
      (K : ℝ) = (N * qfun a b dMax - γ) / (qfun a b dMax - qfun a b dMin) →
      ∑ i, dCan i = K * dMin + (N - K : ℕ) * dMax)
    (hCan_sum_nonint : (¬ ∃ K : ℕ,
      (K : ℝ) = (N * qfun a b dMax - γ) / (qfun a b dMax - qfun a b dMin)) →
      ∀ dStar : ℝ, 0 ≤ dStar →
      qfun a b dStar = γ - ⌊(N * qfun a b dMax - γ) / (qfun a b dMax - qfun a b dMin)⌋₊ *
          qfun a b dMin -
        (N - ⌊(N * qfun a b dMax - γ) / (qfun a b dMax - qfun a b dMin)⌋₊ - 1 : ℕ) *
          qfun a b dMax →
      ∑ i, dCan i = ⌊(N * qfun a b dMax - γ) / (qfun a b dMax - qfun a b dMin)⌋₊ * dMin +
        dStar +
        (N - ⌊(N * qfun a b dMax - γ) / (qfun a b dMax - qfun a b dMin)⌋₊ - 1 : ℕ) * dMax) :
    ∀ d' : Fin N → ℝ, (γ ≤ ∑ i, qfun a b (d' i) ∧ ∀ i, dMin ≤ d' i ∧ d' i ≤ dMax) →
      ∑ i, dCan i ≤ ∑ i, d' i := by
  have hcont_q : Continuous (fun d : Fin N → ℝ ↦ ∑ i, qfun a b (d i)) := by
    have hq := qfun_continuous a b; fun_prop
  have hcont_sum : Continuous (fun d : Fin N → ℝ ↦ ∑ i, d i) := by fun_prop
  set S : Set (Fin N → ℝ) := {d | γ ≤ ∑ i, qfun a b (d i) ∧ ∀ i, dMin ≤ d i ∧ d i ≤ dMax}
  have hK : IsCompact S := isCompact_box_and_ge dMin dMax hcont_q γ
  have hne : S.Nonempty := ⟨dCan, hCan_eq.ge, hCan_box⟩
  rcases hK.exists_isMinOn hne hcont_sum.continuousOn with ⟨dOpt, hdOpt_mem, hdOpt_min⟩
  have hstruct := quad_min_ge_structure ha hb hdMin hMinMax hmin_γ hdOpt_mem.2 hdOpt_mem.1
    fun d' hd' ↦ hdOpt_min hd'
  have hsum_eq : ∑ i, dCan i = ∑ i, dOpt i := by
    by_cases hex : ∃ j : Fin N, dMin < dOpt j ∧ dOpt j < dMax
    · rcases hex with ⟨j0, hj0_lo, hj0_hi⟩
      have hother : ∀ i : Fin N, i ≠ j0 → dOpt i = dMin ∨ dOpt i = dMax := by
        intro i hi
        have hbox := hdOpt_mem.2 i
        by_cases h1 : dOpt i = dMin
        · exact Or.inl h1
        · by_cases h2 : dOpt i = dMax
          · exact Or.inr h2
          · exfalso
            exact hstruct.2 i j0 hi (lt_of_le_of_ne hbox.1 (Ne.symm h1))
              (lt_of_le_of_ne hbox.2 h2) hj0_lo hj0_hi
      have hinfo := quad_boundary_sum_of_one_interior ha hb hdMin hMinMax hstruct.1
        hj0_lo hj0_hi hother
      rcases hinfo with ⟨hnot, hfl, _, hqStar, hsumOpt⟩
      have hcan := hCan_sum_nonint hnot (dOpt j0) (le_trans hdMin hj0_lo.le)
        (by rw [← hfl]; exact hqStar)
      rw [hcan, hsumOpt, ← hfl]
    · push Not at hex
      have hno : ∀ i : Fin N, dOpt i = dMin ∨ dOpt i = dMax := by
        intro i
        have hbox := hdOpt_mem.2 i
        by_cases h1 : dOpt i = dMin
        · exact Or.inl h1
        · exact Or.inr (le_antisymm hbox.2 (hex i (lt_of_le_of_ne hbox.1 (Ne.symm h1))))
      have hinfo := quad_boundary_sum_of_no_interior ha hb hdMin hMinMax hstruct.1 hno
      rcases hinfo with ⟨hKeq, hsumOpt⟩
      rw [hCan_sum_int _ hKeq, hsumOpt]
  intro d' hd'
  rw [hsum_eq]
  exact hdOpt_min hd'

end QuadBoxEngine

end Papers.arxiv_2102_08237
