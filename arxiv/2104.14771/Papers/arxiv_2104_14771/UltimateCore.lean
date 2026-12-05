module

/-
Source paper attribution (adapted work):
- Title: Bi-seasonal discrete time risk model with income rate two
- Authors: Alina Alencenovič, Andrius Grigutis
- Source: arXiv:2104.14771 (v1), https://arxiv.org/abs/2104.14771
  DOI: https://doi.org/10.1080/03610926.2022.2026962
- Copyright © 2021 Alina Alencenovič, Andrius Grigutis. Retained under CC BY 4.0.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided without warranties as stated in Section 5 of CC BY 4.0.
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement notice: Nothing herein implies endorsement by the original authors or licensor.
-/

public import Papers.arxiv_2104_14771.Defs
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Probability.StrongLaw

/-!
# Ultimate-Time Survival Core Recurrence, Limit Identities, and Initial-Value Relations

This module proves the analytical and probabilistic identities governing the ultimate-time survival
probability $\varphi(u)$ of the bi-seasonal discrete-time risk model at income rate $\kappa = 2$:
the two-step convolution recurrence, rearranged system equations for $s_0 \varphi(n)$, finite-sum
and order-exchange identities, the strong-law survival limit $\varphi(\infty) = 1$ under
$\mathbb{E}S < 4$, guaranteed ruin when $\mathbb{E}S = \infty$, the dominated-convergence tail
limit $\lim_{v \to \infty} \sum_{k=0}^{v+4} \varphi(k)\overline{S}(v+4-k) =
\varphi(\infty)\cdot\mathbb{E}S$, and the linear relation linking $\varphi(0), \dots, \varphi(3)$
to $4 - \mathbb{E}S$.

## Main declarations

- `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_eq_sum_range`,
  `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_eq_sum_Icc`,
  `Papers.arxiv_2104_14771.natPMF_conv_zero_mul_biseasonalSurvivalProb`,
  `Papers.arxiv_2104_14771.natPMF_conv_zero_mul_biseasonalSurvivalProb_four`,
  `Papers.arxiv_2104_14771.natPMF_conv_zero_mul_biseasonalSurvivalProb_five`:
  core recurrence and system.
- `Papers.arxiv_2104_14771.sum_biseasonalSurvivalProb_two_eq`,
  `Papers.arxiv_2104_14771.sum_sum_biseasonalSurvivalProb_two_mul_conv`,
  `Papers.arxiv_2104_14771.sum_biseasonalSurvivalProb_two_mul_natTail_sub_eq`:
  finite-sum identities.
- `Papers.arxiv_2104_14771.tendsto_biseasonalSurvivalProb_two_one`,
  `Papers.arxiv_2104_14771.biseasonalUltimateLimit_two_eq_one`,
  `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_eq_zero_of_lintegral_eq_top`,
  `Papers.arxiv_2104_14771.biseasonalUltimateLimit_two_eq_zero_of_lintegral_eq_top`,
  `Papers.arxiv_2104_14771.tendsto_sum_biseasonalSurvivalProb_two_mul_natTail`,
  `Papers.arxiv_2104_14771.tendsto_ofReal_sum_biseasonalSurvivalProb_two_mul_natTail`:
  asymptotic limits.
- `Papers.arxiv_2104_14771.initial_biseasonalSurvivalProb_eq_mul_ultimateLimit`,
  `Papers.arxiv_2104_14771.initial_biseasonalSurvivalProb_pmf_form`,
  `Papers.arxiv_2104_14771.initial_biseasonalSurvivalProb_eq_four_sub_integral`,
  `Papers.arxiv_2104_14771.one_sub_integral_le_biseasonalSurvivalProb_zero`:
  initial-value relations.

## Source correspondence

Anchored to
`Bi-seasonal_discrete_time_risk_model_with_income_rate_two.tex`
(`arXiv:2104.14771v1`):
- Recurrence Eq. (2) (lines 159–167) and Eq. (3) (lines 171–175):
  `biseasonalSurvivalProb_two_eq_sum_range`, `biseasonalSurvivalProb_two_eq_sum_Icc`,
  `natPMF_conv_zero_mul_biseasonalSurvivalProb_four`,
  `natPMF_conv_zero_mul_biseasonalSurvivalProb_five`, `natPMF_conv_zero_mul_biseasonalSurvivalProb`.
- Finite sums Eqs. (4)–(6) (lines 188–209):
  `sum_biseasonalSurvivalProb_two_eq`, `sum_sum_biseasonalSurvivalProb_two_mul_conv`,
  `sum_biseasonalSurvivalProb_two_mul_natTail_sub_eq`.
- Limits Lemma 1, Eqs. (12)–(13) (lines 506–522):
  `biseasonalUltimateLimit_two_eq_one`, `tendsto_biseasonalSurvivalProb_two_one`,
  `tendsto_sum_biseasonalSurvivalProb_two_mul_natTail`,
  `tendsto_ofReal_sum_biseasonalSurvivalProb_two_mul_natTail`.
- Initial relations Eq. (7) (line 213), Eq. (20) (line 801), Eq. (21) (line 808):
  `initial_biseasonalSurvivalProb_eq_mul_ultimateLimit`,
  `initial_biseasonalSurvivalProb_pmf_form`, `initial_biseasonalSurvivalProb_eq_four_sub_integral`,
  `one_sub_integral_le_biseasonalSurvivalProb_zero`.

## Formalization notes

- In `arXiv:2104.14771v1`, Section 1, line 175 (the general-$n$ row of Eq. (3)), the displayed
  equation prints $-\varphi(n - 4)$ on the right-hand side, whereas setting $u = n - 4$ in Eq. (2)
  (line 166) and isolating $s_0 \varphi(n)$ yields $+\varphi(n - 4)$, matching line 171 ($n = 4$,
  $+\varphi(0)$) and the recurrence formulas in Section 2 (line 290) and Section 3 (line 570).
  `Papers.arxiv_2104_14771.natPMF_conv_zero_mul_biseasonalSurvivalProb` proves the $+\varphi(n - 4)$
  identity.
-/

public section

namespace Papers.arxiv_2104_14771

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Core two-step ultimate survival recurrence and system equations -/

private lemma biseasonalSurplus_two_shiftTwo_eq {u : ℕ} (s : ℕ) {ω : ℕ → ℕ}
    (hsum : ω 0 + ω 1 ≤ u + 4) :
    biseasonalSurplus u 2 canonicalClaimSeq (s + 2) ω =
      biseasonalSurplus (u + 4 - (ω 0 + ω 1)) 2 canonicalClaimSeq s (fun k : ℕ ↦ ω (k + 2)) := by
  induction s with
  | zero =>
    rw [show (0 + 2 : ℕ) = 1 + 1 from rfl, biseasonalSurplus_succ, biseasonalSurplus_one,
      biseasonalSurplus_zero, canonicalClaimSeq_succ, canonicalClaimSeq_succ]; omega
  | succ s ih =>
    rw [show s + 1 + 2 = (s + 2) + 1 by omega, biseasonalSurplus_succ, ih, biseasonalSurplus_succ,
      canonicalClaimSeq_succ, canonicalClaimSeq_succ]

private lemma mem_biseasonalSurvivalEvent_two_canonical_iff (u : ℕ) (ω : ℕ → ℕ) :
    ω ∈ biseasonalSurvivalEvent u 2 canonicalClaimSeq ↔
      ω 0 < u + 2 ∧ ω 0 + ω 1 < u + 4 ∧
        (fun k : ℕ ↦ ω (k + 2)) ∈
          biseasonalSurvivalEvent (u + 4 - (ω 0 + ω 1)) 2 canonicalClaimSeq := by
  rw [mem_biseasonalSurvivalEvent, mem_biseasonalSurvivalEvent]
  have h1 : 0 < biseasonalSurplus u 2 canonicalClaimSeq 1 ω ↔ ω 0 < u + 2 := by
    rw [biseasonalSurplus_one, canonicalClaimSeq_succ]; omega
  have h2 : 0 < biseasonalSurplus u 2 canonicalClaimSeq 2 ω ↔ ω 0 + ω 1 < u + 4 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, biseasonalSurplus_succ, biseasonalSurplus_one,
      canonicalClaimSeq_succ, canonicalClaimSeq_succ]; omega
  refine ⟨fun hall ↦ ?_, fun ⟨ha, hb, htail⟩ t ht ↦ ?_⟩
  · have ha : ω 0 < u + 2 := h1.mp (hall 1 le_rfl)
    have hb : ω 0 + ω 1 < u + 4 := h2.mp (hall 2 (by omega))
    refine ⟨ha, hb, fun s hs ↦ ?_⟩
    rw [← biseasonalSurplus_two_shiftTwo_eq s hb.le]; exact hall (s + 2) (by omega)
  · rcases (by omega : t = 1 ∨ t = 2 ∨ 3 ≤ t) with rfl | rfl | ht3
    · exact h1.mpr ha
    · exact h2.mpr hb
    · rw [show t = (t - 2) + 2 by omega, biseasonalSurplus_two_shiftTwo_eq (t - 2) hb.le]
      exact htail (t - 2) (by omega)

private lemma sum_Icc_one_three (f : ℕ → ℝ) : ∑ k ∈ Finset.Icc 1 3, f k = f 1 + f 2 + f 3 := by
  rw [show Finset.Icc (1 : ℕ) 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

private lemma sum_range_eq_add_Icc {a b : ℕ} (hab : a ≤ b + 1) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (b + 1), f k = ∑ k ∈ Finset.range a, f k + ∑ k ∈ Finset.Icc a b, f k := by
  have hunion : Finset.range (b + 1) = Finset.range a ∪ Finset.Icc a b := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range a) (Finset.Icc a b) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2; omega
  rw [hunion, Finset.sum_union hdisj]

section CoreRecurrence
variable (μX μY : Measure ℕ) [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

/-- Conditioning on `(X_1, Y_1)` expresses $\varphi(u)$ at income rate $\kappa = 2$ as
$\sum_{k=0}^{u+3} \varphi(u + 4 - k) s_k - (x_{u+3} y_0 + x_{u+2} y_1)\varphi(1)
- x_{u+2} y_0 \varphi(2)$. -/
theorem biseasonalSurvivalProb_two_eq_sum_range (u : ℕ) :
    biseasonalSurvivalProb μX μY 2 u =
      ∑ k ∈ Finset.range (u + 4), biseasonalSurvivalProb μX μY 2 (u + 4 - k) * natPMF (μX ∗ μY) k -
      (natPMF μX (u + 3) * natPMF μY 0 + natPMF μX (u + 2) * natPMF μY 1) *
        biseasonalSurvivalProb μX μY 2 1 -
      natPMF μX (u + 2) * natPMF μY 0 * biseasonalSurvivalProb μX μY 2 2 := by
  let P : Measure (ℕ → ℕ) := biseasonalLaw μX μY
  let Q : Measure ((ℕ × ℕ) × (ℕ → ℕ)) := (μX.prod μY).prod P
  let Ψ : (ℕ → ℕ) → (ℕ × ℕ) × (ℕ → ℕ) := fun ω ↦ ((ω 0, ω 1), fun k : ℕ ↦ ω (k + 2))
  let B : Finset (ℕ × ℕ) :=
    (Finset.range (u + 4) ×ˢ Finset.range (u + 4)).filter fun p ↦ p.1 + p.2 < u + 4
  let A : Finset (ℕ × ℕ) := B.filter fun p ↦ p.1 < u + 2
  let C : Finset (ℕ × ℕ) := B.filter fun p ↦ ¬ p.1 < u + 2
  let R : ℕ × ℕ → Set ((ℕ × ℕ) × (ℕ → ℕ)) := fun p ↦
    ({p} : Set (ℕ × ℕ)) ×ˢ biseasonalSurvivalEvent (u + 4 - (p.1 + p.2)) 2 canonicalClaimSeq
  let term : ℕ × ℕ → ℝ := fun p ↦
    natPMF μX p.1 * natPMF μY p.2 * biseasonalSurvivalProb μX μY 2 (u + 4 - (p.1 + p.2))
  have hpre : biseasonalSurvivalEvent u 2 canonicalClaimSeq = Ψ ⁻¹' (⋃ p ∈ A, R p) := by
    ext ω; rw [mem_biseasonalSurvivalEvent_two_canonical_iff, Set.mem_preimage, Set.mem_iUnion₂]
    refine ⟨fun ⟨ha, hb, htail⟩ ↦ ⟨(ω 0, ω 1), ?_, rfl, htail⟩, fun ⟨⟨x, y⟩, hmem, hp, htail⟩ ↦ ?_⟩
    · simp only [A, B, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    · dsimp [Ψ] at hp htail; rw [Set.mem_singleton_iff, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      simp only [A, B, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem
      exact ⟨hmem.2, hmem.1.2, htail⟩
  have hR_meas (p : ℕ × ℕ) : MeasurableSet (R p) :=
    (measurableSet_singleton p).prod
      (measurableSet_biseasonalSurvivalEvent _ _ measurable_canonicalClaimSeq)
  have hR_disj : Set.PairwiseDisjoint (↑A : Set (ℕ × ℕ)) R := fun _ _ _ _ hpq ↦
    Set.disjoint_left.mpr fun _ hzp hzq ↦ hpq (hzp.1.symm.trans hzq.1)
  have hQ_rect (p : ℕ × ℕ) : Q.real (R p) = term p := by
    have hsing : ({p} : Set (ℕ × ℕ)) = ({p.1} : Set ℕ) ×ˢ ({p.2} : Set ℕ) := by
      ext ⟨a, b⟩; simp [Prod.ext_iff]
    rw [measureReal_def, Measure.prod_prod, hsing, Measure.prod_prod, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def,
      ← natPMF_def, ← natPMF_def, ← biseasonalSurvivalProb_def]
  have hprob_eq : biseasonalSurvivalProb μX μY 2 u = ∑ p ∈ A, term p := by
    rw [biseasonalSurvivalProb_def, hpre, measureReal_def,
      ← Measure.map_apply (by fun_prop) (Finset.measurableSet_biUnion A fun p _ ↦ hR_meas p),
      biseasonalLaw_map_headPair_shiftTwo μX μY, ← measureReal_def,
      measureReal_biUnion_finset hR_disj fun p _ ↦ hR_meas p]
    exact Finset.sum_congr rfl fun p _ ↦ hQ_rect p
  have hsplit : ∑ p ∈ A, term p = ∑ p ∈ B, term p - ∑ p ∈ C, term p := by
    have hunion : A ∪ C = B := Finset.filter_union_filter_not_eq (fun p ↦ p.1 < u + 2) B
    have hdisj : Disjoint A C := Finset.disjoint_filter_filter_not B B (fun p ↦ p.1 < u + 2)
    linarith [Finset.sum_union hdisj (f := term), congrArg (fun s ↦ ∑ p ∈ s, term p) hunion]
  have hsumB : ∑ p ∈ B, term p = ∑ k ∈ Finset.range (u + 4),
      biseasonalSurvivalProb μX μY 2 (u + 4 - k) * natPMF (μX ∗ μY) k := by
    have hbij : ∑ k ∈ Finset.range (u + 4), ∑ j ∈ Finset.range (k + 1), term (j, k - j) =
        ∑ p ∈ B, term p := by
      rw [Finset.sum_sigma']
      refine Finset.sum_nbij' (fun x ↦ (x.2, x.1 - x.2)) (fun p ↦ ⟨p.1 + p.2, p.1⟩)
        ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro ⟨k, j⟩ hkj; simp only [Finset.mem_sigma, Finset.mem_range] at hkj
        simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
      · intro ⟨a, b⟩ hp
        simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · intro ⟨k, j⟩ hkj; simp only [Finset.mem_sigma, Finset.mem_range] at hkj
        exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp))
      · intro ⟨a, b⟩ _; exact Prod.ext (by dsimp) (by dsimp; omega)
    rw [← hbij]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [natPMF_conv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    dsimp [term]; rw [show j + (k - j) = k by have := Finset.mem_range.mp hj; omega]; ring
  have hC_eq : C = {(u + 2, 0), (u + 2, 1), (u + 3, 0)} := by
    ext ⟨a, b⟩
    simp only [C, B, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]; omega
  rw [hprob_eq, hsplit, hsumB, hC_eq, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton]
  dsimp [term]; rw [show u + 4 - (u + 2) = 2 by omega, show u + 4 - (u + 3) = 1 by omega]; ring

/-- Core two-step convolution recurrence for $\varphi(u)$ at income rate $\kappa = 2$:
$\varphi(u) = \sum_{k=1}^{u+4} \varphi(k) s_{u+4-k} - (x_{u+3} y_0 + x_{u+2} y_1)\varphi(1)
- x_{u+2} y_0 \varphi(2)$. -/
theorem biseasonalSurvivalProb_two_eq_sum_Icc (u : ℕ) :
    biseasonalSurvivalProb μX μY 2 u =
      ∑ k ∈ Finset.Icc 1 (u + 4), biseasonalSurvivalProb μX μY 2 k * natPMF (μX ∗ μY) (u + 4 - k) -
      (natPMF μX (u + 3) * natPMF μY 0 + natPMF μX (u + 2) * natPMF μY 1) *
        biseasonalSurvivalProb μX μY 2 1 -
      natPMF μX (u + 2) * natPMF μY 0 * biseasonalSurvivalProb μX μY 2 2 := by
  rw [biseasonalSurvivalProb_two_eq_sum_range]
  suffices h : ∑ k ∈ Finset.range (u + 4),
        biseasonalSurvivalProb μX μY 2 (u + 4 - k) * natPMF (μX ∗ μY) k =
      ∑ k ∈ Finset.Icc 1 (u + 4),
        biseasonalSurvivalProb μX μY 2 k * natPMF (μX ∗ μY) (u + 4 - k) by rw [h]
  refine Finset.sum_nbij' (fun k ↦ u + 4 - k) (fun k ↦ u + 4 - k)
    (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
    (fun k hk ↦ by rw [Finset.mem_range] at hk; omega)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega) fun k hk ↦ by
      rw [Finset.mem_range] at hk; rw [show u + 4 - (u + 4 - k) = k by omega]

/-- Rearranged recurrence system equation for $s_0 \varphi(n)$ when $n \ge 4$:
$s_0 \varphi(n) = \varphi(n - 4) + (x_{n-1} y_0 + x_{n-2} y_1)\varphi(1) + x_{n-2} y_0 \varphi(2)
- \sum_{k=1}^{n-1} \varphi(k) s_{n-k}$. -/
theorem natPMF_conv_zero_mul_biseasonalSurvivalProb {n : ℕ} (hn : 4 ≤ n) :
    natPMF (μX ∗ μY) 0 * biseasonalSurvivalProb μX μY 2 n =
      biseasonalSurvivalProb μX μY 2 (n - 4) +
        (natPMF μX (n - 1) * natPMF μY 0 + natPMF μX (n - 2) * natPMF μY 1) *
          biseasonalSurvivalProb μX μY 2 1 +
        natPMF μX (n - 2) * natPMF μY 0 * biseasonalSurvivalProb μX μY 2 2 -
        ∑ k ∈ Finset.Icc 1 (n - 1),
          biseasonalSurvivalProb μX μY 2 k * natPMF (μX ∗ μY) (n - k) := by
  have hmain := biseasonalSurvivalProb_two_eq_sum_Icc μX μY (n - 4)
  rw [show n - 4 + 4 = (n - 1) + 1 by omega, show n - 4 + 3 = n - 1 by omega,
    show n - 4 + 2 = n - 2 by omega, Finset.sum_Icc_succ_top (by omega : 1 ≤ (n - 1) + 1),
    show (n - 1) + 1 = n by omega, Nat.sub_self] at hmain
  linarith

/-- First rearranged system equation at $n = 4$: $s_0 \varphi(4) = \varphi(0) +
(-s_3 + x_3 y_0 + x_2 y_1)\varphi(1) + (-s_2 + x_2 y_0)\varphi(2) - s_1 \varphi(3)$. -/
theorem natPMF_conv_zero_mul_biseasonalSurvivalProb_four :
    natPMF (μX ∗ μY) 0 * biseasonalSurvivalProb μX μY 2 4 =
      biseasonalSurvivalProb μX μY 2 0 +
        (-natPMF (μX ∗ μY) 3 + natPMF μX 3 * natPMF μY 0 + natPMF μX 2 * natPMF μY 1) *
          biseasonalSurvivalProb μX μY 2 1 +
        (-natPMF (μX ∗ μY) 2 + natPMF μX 2 * natPMF μY 0) * biseasonalSurvivalProb μX μY 2 2 -
        natPMF (μX ∗ μY) 1 * biseasonalSurvivalProb μX μY 2 3 := by
  rw [natPMF_conv_zero_mul_biseasonalSurvivalProb μX μY (by omega : 4 ≤ 4), sum_Icc_one_three]
  norm_num; ring

/-- Second rearranged system equation at $n = 5$: $s_0 \varphi(5) =
(1 - s_4 + x_4 y_0 + x_3 y_1)\varphi(1) + (-s_3 + x_3 y_0)\varphi(2) - s_2 \varphi(3)
- s_1 \varphi(4)$. -/
theorem natPMF_conv_zero_mul_biseasonalSurvivalProb_five :
    natPMF (μX ∗ μY) 0 * biseasonalSurvivalProb μX μY 2 5 =
      (1 - natPMF (μX ∗ μY) 4 + natPMF μX 4 * natPMF μY 0 + natPMF μX 3 * natPMF μY 1) *
        biseasonalSurvivalProb μX μY 2 1 +
      (-natPMF (μX ∗ μY) 3 + natPMF μX 3 * natPMF μY 0) * biseasonalSurvivalProb μX μY 2 2 -
      natPMF (μX ∗ μY) 2 * biseasonalSurvivalProb μX μY 2 3 -
      natPMF (μX ∗ μY) 1 * biseasonalSurvivalProb μX μY 2 4 := by
  rw [natPMF_conv_zero_mul_biseasonalSurvivalProb μX μY (by omega : 4 ≤ 5),
    show (5 - 1 : ℕ) = 4 from rfl, Finset.sum_Icc_succ_top (by decide : 1 ≤ 4), sum_Icc_one_three]
  norm_num; ring

/-! ### Finite-horizon summation and order-exchange identities -/

private lemma sum_range_natPMF_shift (μ : Measure ℕ) [IsFiniteMeasure μ] (a v : ℕ) :
    ∑ u ∈ Finset.range (v + 1), natPMF μ (u + (a + 1)) = natCDF μ (v + (a + 1)) - natCDF μ a := by
  induction v with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]; linarith [natCDF_succ μ a]
  | succ v ih =>
    rw [Finset.sum_range_succ, ih, show v + 1 + (a + 1) = (v + (a + 1)) + 1 by omega,
      natCDF_succ μ (v + (a + 1))]; ring

/-- Summing the core survival recurrence over $0 \le u \le v$ expresses $\sum_{u=0}^v \varphi(u)$
via the double convolution sum and CDF increments of $X$. -/
theorem sum_biseasonalSurvivalProb_two_eq (v : ℕ) :
    ∑ u ∈ Finset.range (v + 1), biseasonalSurvivalProb μX μY 2 u =
      ∑ u ∈ Finset.range (v + 1), ∑ k ∈ Finset.Icc 1 (u + 4),
          biseasonalSurvivalProb μX μY 2 k * natPMF (μX ∗ μY) (u + 4 - k) -
      ((natCDF μX (v + 3) - natCDF μX 2) * natPMF μY 0 +
        (natCDF μX (v + 2) - natCDF μX 1) * natPMF μY 1) * biseasonalSurvivalProb μX μY 2 1 -
      (natCDF μX (v + 2) - natCDF μX 1) * natPMF μY 0 * biseasonalSurvivalProb μX μY 2 2 := by
  rw [Finset.sum_congr rfl fun u _ ↦ biseasonalSurvivalProb_two_eq_sum_Icc μX μY u,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    sum_range_natPMF_shift μX 2 v, sum_range_natPMF_shift μX 1 v]

/-- Interchanging the summation order in $\sum_{u=0}^v \sum_{k=1}^{u+4} \varphi(k) s_{u+4-k}$ yields
$\sum_{k=1}^3 \varphi(k)(S(v + 4 - k) - S(3 - k)) + \sum_{k=4}^{v+4} \varphi(k) S(v + 4 - k)$. -/
theorem sum_sum_biseasonalSurvivalProb_two_mul_conv (v : ℕ) :
    ∑ u ∈ Finset.range (v + 1), ∑ k ∈ Finset.Icc 1 (u + 4),
        biseasonalSurvivalProb μX μY 2 k * natPMF (μX ∗ μY) (u + 4 - k) =
      ∑ k ∈ Finset.Icc 1 3, biseasonalSurvivalProb μX μY 2 k *
          (natCDF (μX ∗ μY) (v + 4 - k) - natCDF (μX ∗ μY) (3 - k)) +
      ∑ k ∈ Finset.Icc 4 (v + 4),
        biseasonalSurvivalProb μX μY 2 k * natCDF (μX ∗ μY) (v + 4 - k) := by
  let φ := biseasonalSurvivalProb μX μY 2
  let S := μX ∗ μY
  change ∑ u ∈ Finset.range (v + 1), ∑ k ∈ Finset.Icc 1 (u + 4), φ k * natPMF S (u + 4 - k) =
    ∑ k ∈ Finset.Icc 1 3, φ k * (natCDF S (v + 4 - k) - natCDF S (3 - k)) +
      ∑ k ∈ Finset.Icc 4 (v + 4), φ k * natCDF S (v + 4 - k)
  induction v with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Finset.Icc_self, Nat.sub_self,
      natCDF_zero]
    rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 4)]
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ 3 := (Finset.mem_Icc.mp hk).2
    rw [show 4 - k = (3 - k) + 1 by omega, natCDF_succ S (3 - k)]; ring
  | succ v ih =>
    rw [Finset.sum_range_succ, ih, show v + 1 + 4 = v + 5 by omega]
    have hsplit1 : Finset.Icc 1 (v + 5) = Finset.Icc 1 3 ∪ Finset.Icc 4 (v + 5) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj1 : Disjoint (Finset.Icc 1 3) (Finset.Icc 4 (v + 5)) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by simp only [Finset.mem_Icc] at hk1 hk2; omega
    rw [hsplit1, Finset.sum_union hdisj1, Finset.sum_Icc_succ_top (by omega : 4 ≤ v + 5),
      Finset.sum_Icc_succ_top (by omega : 4 ≤ v + 5), Nat.sub_self, natCDF_zero]
    have hpart1 : ∑ k ∈ Finset.Icc 1 3, φ k * (natCDF S (v + 4 - k) - natCDF S (3 - k)) +
          ∑ k ∈ Finset.Icc 1 3, φ k * natPMF S (v + 5 - k) =
        ∑ k ∈ Finset.Icc 1 3, φ k * (natCDF S (v + 5 - k) - natCDF S (3 - k)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [show v + 5 - k = (v + 4 - k) + 1 by have := (Finset.mem_Icc.mp hk).2; omega,
        natCDF_succ S (v + 4 - k)]; ring
    have hpart2 : ∑ k ∈ Finset.Icc 4 (v + 4), φ k * natCDF S (v + 4 - k) +
          ∑ k ∈ Finset.Icc 4 (v + 4), φ k * natPMF S (v + 5 - k) =
        ∑ k ∈ Finset.Icc 4 (v + 4), φ k * natCDF S (v + 5 - k) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [show v + 5 - k = (v + 4 - k) + 1 by have := (Finset.mem_Icc.mp hk).2; omega,
        natCDF_succ S (v + 4 - k)]; ring
    linarith [hpart1, hpart2]

/-- Pre-limit identity expressing
$\sum_{k=0}^{v+4} \varphi(k)\overline{S}(v + 4 - k) - \sum_{u=v+1}^{v+4} \varphi(u)$ in terms of
initial survival probabilities $\varphi(0), \dots, \varphi(3)$. -/
theorem sum_biseasonalSurvivalProb_two_mul_natTail_sub_eq (v : ℕ) :
    ∑ k ∈ Finset.range (v + 5), biseasonalSurvivalProb μX μY 2 k * natTail (μX ∗ μY) (v + 4 - k) -
      ∑ u ∈ Finset.Icc (v + 1) (v + 4), biseasonalSurvivalProb μX μY 2 u =
    ∑ k ∈ Finset.Icc 1 3, biseasonalSurvivalProb μX μY 2 k *
        (natCDF (μX ∗ μY) (v + 4 - k) - natCDF (μX ∗ μY) (3 - k)) -
      ∑ k ∈ Finset.range 4, biseasonalSurvivalProb μX μY 2 k * natCDF (μX ∗ μY) (v + 4 - k) -
      ((natCDF μX (v + 3) - natCDF μX 2) * natPMF μY 0 +
        (natCDF μX (v + 2) - natCDF μX 1) * natPMF μY 1) * biseasonalSurvivalProb μX μY 2 1 -
      (natCDF μX (v + 2) - natCDF μX 1) * natPMF μY 0 * biseasonalSurvivalProb μX μY 2 2 := by
  have htail_exp : ∑ k ∈ Finset.range (v + 5),
        biseasonalSurvivalProb μX μY 2 k * natTail (μX ∗ μY) (v + 4 - k) =
      ∑ k ∈ Finset.range (v + 5), biseasonalSurvivalProb μX μY 2 k -
        ∑ k ∈ Finset.range (v + 5),
          biseasonalSurvivalProb μX μY 2 k * natCDF (μX ∗ μY) (v + 4 - k) := by
    simp_rw [natTail_def, mul_sub, mul_one]; exact Finset.sum_sub_distrib _ _
  have hsum_u := sum_range_eq_add_Icc (a := v + 1) (b := v + 4) (by omega)
    (biseasonalSurvivalProb μX μY 2)
  have hsum_k := sum_range_eq_add_Icc (a := 4) (b := v + 4) (by omega)
    (fun k ↦ biseasonalSurvivalProb μX μY 2 k * natCDF (μX ∗ μY) (v + 4 - k))
  have hmain := sum_biseasonalSurvivalProb_two_eq μX μY v
  rw [sum_sum_biseasonalSurvivalProb_two_mul_conv μX μY v] at hmain
  linarith [htail_exp, hsum_u, hsum_k, hmain]

end CoreRecurrence

/-! ### Strong-law asymptotic survival limit $\varphi(\infty)$ and tail-weighted limit -/

private lemma sum_range_pairSum_sub_four (n : ℕ) (ω : ℕ → ℕ) :
    ∑ m ∈ Finset.range n, ((ω (2 * m) : ℤ) + (ω (2 * m + 1) : ℤ) - 4) =
      (∑ m ∈ Finset.range n, (ω (2 * m) + ω (2 * m + 1)) : ℕ) - 4 * (n : ℤ) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_comm (n : ℤ) 4]; push_cast; rfl

private lemma sum_Icc_canonicalClaimSeq_sub_two_even (n : ℕ) (ω : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 (2 * n), ((canonicalClaimSeq i ω : ℤ) - 2) =
      ∑ m ∈ Finset.range n, ((ω (2 * m) : ℤ) + (ω (2 * m + 1) : ℤ) - 4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * n + 2),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * n + 1), ih, Finset.sum_range_succ,
      canonicalClaimSeq_succ, canonicalClaimSeq_succ]; ring

private lemma sum_Icc_canonicalClaimSeq_sub_two_odd_le (n : ℕ) (ω : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 (2 * n + 1), ((canonicalClaimSeq i ω : ℤ) - 2) ≤
      ∑ m ∈ Finset.range (n + 1), ((ω (2 * m) : ℤ) + (ω (2 * m + 1) : ℤ) - 4) + 2 := by
  have heven := sum_Icc_canonicalClaimSeq_sub_two_even (n + 1) ω
  rw [show 2 * (n + 1) = 2 * n + 2 by omega, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * n + 2),
    canonicalClaimSeq_succ] at heven
  linarith [Int.natCast_nonneg (ω (2 * n + 1))]

private lemma pairwise_indepFun_pairSum_real (μX μY : Measure ℕ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] :
    Pairwise fun i j ↦
      IndepFun (fun ω : ℕ → ℕ ↦ ((ω (2 * i) + ω (2 * i + 1) : ℕ) : ℝ))
        (fun ω : ℕ → ℕ ↦ ((ω (2 * j) + ω (2 * j + 1) : ℕ) : ℝ))
        (biseasonalLaw μX μY) :=
  fun _ _ hij ↦ ((iIndepFun_pairSum_biseasonalLaw μX μY).indepFun hij).comp
    measurable_from_top measurable_from_top

private lemma identDistrib_pairSum_real (μX μY : Measure ℕ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] (m : ℕ) :
    IdentDistrib (fun ω : ℕ → ℕ ↦ ((ω (2 * m) + ω (2 * m + 1) : ℕ) : ℝ))
      (fun ω : ℕ → ℕ ↦ ((ω (2 * 0) + ω (2 * 0 + 1) : ℕ) : ℝ))
      (biseasonalLaw μX μY) (biseasonalLaw μX μY) :=
  ({ aemeasurable_fst := (hasLaw_pairSum_biseasonalLaw μX μY m).aemeasurable
     aemeasurable_snd := (hasLaw_pairSum_biseasonalLaw μX μY 0).aemeasurable
     map_eq := (hasLaw_pairSum_biseasonalLaw μX μY m).map_eq.trans
       (hasLaw_pairSum_biseasonalLaw μX μY 0).map_eq.symm } :
    IdentDistrib _ _ _ _).comp measurable_from_top

section AsymptoticLimits
variable {μX μY : Measure ℕ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

/-- Under the net profit condition $\mathbb{E}S < 4$, the ultimate-time survival probability
$\varphi(u)$ at income rate $\kappa = 2$ converges to `1` as $u \to \infty$. -/
theorem tendsto_biseasonalSurvivalProb_two_one (hnet : HasNetProfitCondition μX μY) :
    Tendsto (biseasonalSurvivalProb μX μY 2) atTop (𝓝 1) := by
  let P : Measure (ℕ → ℕ) := biseasonalLaw μX μY
  let ξ : ℕ → (ℕ → ℕ) → ℝ := fun m ω ↦ ((ω (2 * m) + ω (2 * m + 1) : ℕ) : ℝ)
  have hint0 : Integrable (ξ 0) P :=
    (hasLaw_pairSum_biseasonalLaw μX μY 0).integrable_fun_comp hnet.integrable
  have hmean0 : (∫ ω, ξ 0 ω ∂P) = ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY) :=
    (hasLaw_pairSum_biseasonalLaw μX μY 0).integral_comp (by fun_prop)
  have hsl := strong_law_ae_real ξ hint0 (pairwise_indepFun_pairSum_real μX μY)
    (identDistrib_pairSum_real μX μY)
  rw [hmean0] at hsl
  have hae_union : ∀ᵐ ω ∂P, ω ∈ ⋃ u : ℕ, biseasonalSurvivalEvent u 2 canonicalClaimSeq := by
    filter_upwards [hsl] with ω hω
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hω.eventually (gt_mem_nhds hnet.integral_lt_four))
    let N₁ : ℕ := max N 1
    have hneg : ∀ n : ℕ, N₁ ≤ n →
        ∑ m ∈ Finset.range n, ((ω (2 * m) : ℤ) + (ω (2 * m + 1) : ℤ) - 4) < 0 := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmul : ∑ m ∈ Finset.range n, ξ m ω < 4 * (n : ℝ) :=
        (div_lt_iff₀ hn_pos).mp (hN n (le_of_max_le_left hn))
      have hcast : (((∑ m ∈ Finset.range n, (ω (2 * m) + ω (2 * m + 1))) : ℕ) : ℝ) <
          ((4 * n : ℕ) : ℝ) := by simpa [ξ] using hmul
      have hnat := Nat.cast_lt.mp hcast
      rw [sum_range_pairSum_sub_four]; omega
    let D : ℕ → ℤ := fun t ↦ ∑ i ∈ Finset.Icc 1 t, ((canonicalClaimSeq i ω : ℤ) - 2)
    let M : ℕ := (Finset.Icc 1 (2 * N₁)).sup (fun t ↦ (D t).toNat) + 2
    rw [Set.mem_iUnion]
    refine ⟨M, mem_biseasonalSurvivalEvent.mpr fun t ht1 ↦ ?_⟩
    rw [pos_biseasonalSurplus_iff_sum_sub_lt]
    by_cases ht_le : t ≤ 2 * N₁
    · have hle_sup := Finset.le_sup (f := fun s ↦ (D s).toNat) (Finset.mem_Icc.mpr ⟨ht1, ht_le⟩)
      have hD_le := Int.self_le_toNat (D t)
      change D t < (M : ℤ); dsimp [M]; omega
    · rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
      · have hlt0 := hneg k (by omega)
        rw [← sum_Icc_canonicalClaimSeq_sub_two_even k ω] at hlt0; dsimp [M]; omega
      · have hlt0 := hneg (k + 1) (by omega)
        have hodd := sum_Icc_canonicalClaimSeq_sub_two_odd_le k ω; dsimp [M]; omega
  have hunion_one : P (⋃ u : ℕ, biseasonalSurvivalEvent u 2 canonicalClaimSeq) = 1 := by
    have hcompl : P (⋃ u : ℕ, biseasonalSurvivalEvent u 2 canonicalClaimSeq)ᶜ = 0 :=
      ae_iff.mp hae_union
    have hm : MeasurableSet (⋃ u : ℕ, biseasonalSurvivalEvent u 2 canonicalClaimSeq) :=
      MeasurableSet.iUnion fun u ↦
        measurableSet_biseasonalSurvivalEvent u 2 measurable_canonicalClaimSeq
    rw [← compl_compl (⋃ u : ℕ, biseasonalSurvivalEvent u 2 canonicalClaimSeq),
      prob_compl_eq_one_sub hm.compl, hcompl, tsub_zero]
  have hmono_set : Monotone fun u : ℕ ↦ biseasonalSurvivalEvent u 2 canonicalClaimSeq := by
    intro u v huv ω hω; rw [mem_biseasonalSurvivalEvent] at hω ⊢
    intro t ht1; have hlt := hω t ht1; rw [biseasonalSurplus_def] at hlt ⊢; omega
  have htend_real := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
    (hunion_one ▸ tendsto_measure_iUnion_atTop hmono_set)
  rw [ENNReal.toReal_one] at htend_real
  exact htend_real.congr fun u ↦ by
    dsimp [P]; rw [← measureReal_def, ← biseasonalSurvivalProb_def]

/-- Under the net profit condition $\mathbb{E}S < 4$, $\varphi(\infty) = 1$ at $\kappa = 2$. -/
theorem biseasonalUltimateLimit_two_eq_one (hnet : HasNetProfitCondition μX μY) :
    biseasonalUltimateLimit μX μY 2 = 1 :=
  tendsto_nhds_unique (tendsto_biseasonalSurvivalProb_atTop μX μY 2)
    (tendsto_biseasonalSurvivalProb_two_one hnet)

/-- Bochner-integral form of `tendsto_biseasonalSurvivalProb_two_one` when $\mathbb{E}S < 4$. -/
theorem tendsto_biseasonalSurvivalProb_two_one_of_integral_lt_four
    (hInt : Integrable (fun m : ℕ ↦ (m : ℝ)) (μX ∗ μY))
    (hlt : (∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) < 4) :
    Tendsto (biseasonalSurvivalProb μX μY 2) atTop (𝓝 1) :=
  tendsto_biseasonalSurvivalProb_two_one
    ((hasNetProfitCondition_iff_integral μX μY).mpr ⟨hInt, hlt⟩)

/-- Bochner-integral form of `biseasonalUltimateLimit_two_eq_one` when $\mathbb{E}S < 4$. -/
theorem biseasonalUltimateLimit_two_eq_one_of_integral_lt_four
    (hInt : Integrable (fun m : ℕ ↦ (m : ℝ)) (μX ∗ μY))
    (hlt : (∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) < 4) :
    biseasonalUltimateLimit μX μY 2 = 1 :=
  biseasonalUltimateLimit_two_eq_one ((hasNetProfitCondition_iff_integral μX μY).mpr ⟨hInt, hlt⟩)

/-- When $\int m \, d(\mu_X * \mu_Y) = \infty$, $\varphi(u) = 0$ for every reserve `u : ℕ`. -/
theorem biseasonalSurvivalProb_two_eq_zero_of_lintegral_eq_top
    (htop : (∫⁻ m : ℕ, (m : ENNReal) ∂(μX ∗ μY)) = ⊤) (u : ℕ) :
    biseasonalSurvivalProb μX μY 2 u = 0 := by
  let P : Measure (ℕ → ℕ) := biseasonalLaw μX μY
  let ξ : ℕ → (ℕ → ℕ) → ℝ := fun m ω ↦ ((ω (2 * m) + ω (2 * m + 1) : ℕ) : ℝ)
  have hmean_top : ∫⁻ ω, ENNReal.ofReal (ξ 0 ω) ∂P = ⊤ := by
    have hcast : (fun ω : ℕ → ℕ ↦ ENNReal.ofReal (ξ 0 ω)) =
        fun ω ↦ ((ω (2 * 0) + ω (2 * 0 + 1) : ℕ) : ENNReal) :=
      funext fun _ ↦ ENNReal.ofReal_natCast _
    rw [hcast,
      (hasLaw_pairSum_biseasonalLaw μX μY 0).lintegral_comp measurable_from_top.aemeasurable, htop]
  have hneg : ∫⁻ ω, ENNReal.ofReal (-ξ 0 ω) ∂P ≠ ⊤ := by
    have hzero : ∀ ω : ℕ → ℕ, ENNReal.ofReal (-ξ 0 ω) = 0 := fun ω ↦
      ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg _))
    rw [lintegral_congr hzero, lintegral_zero]
    exact ENNReal.zero_ne_top
  have hsl := TauCeti.Probability.strong_law_ae_real_of_lintegral_eq_top ξ
    (pairwise_indepFun_pairSum_real μX μY) (identDistrib_pairSum_real μX μY) hneg hmean_top
  have hae_not : ∀ᵐ ω ∂P, ω ∉ biseasonalSurvivalEvent u 2 canonicalClaimSeq := by
    filter_upwards [hsl] with ω hω hsurv
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_atTop.mp hω) ((u : ℝ) + 4))
    let n : ℕ := max N 1
    have hn1 : 1 ≤ n := le_max_right N 1
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    have hmul : ((u : ℝ) + 4) * (n : ℝ) ≤ ∑ m ∈ Finset.range n, ξ m ω :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))).mp (hN n (le_max_left N 1))
    have hu_nonneg : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
    have hlin : (u : ℝ) + 4 * (n : ℝ) ≤ ∑ m ∈ Finset.range n, ξ m ω := by nlinarith
    have hcast : ((u + 4 * n : ℕ) : ℝ) ≤
        (((∑ m ∈ Finset.range n, (ω (2 * m) + ω (2 * m + 1))) : ℕ) : ℝ) := by simpa [ξ] using hlin
    have hnat := Nat.cast_le.mp hcast
    have hsub : (u : ℤ) ≤ ∑ m ∈ Finset.range n, ((ω (2 * m) : ℤ) + (ω (2 * m + 1) : ℤ) - 4) := by
      rw [sum_range_pairSum_sub_four]; omega
    rw [mem_biseasonalSurvivalEvent] at hsurv
    have hpos_2n : ∑ i ∈ Finset.Icc 1 (2 * n), ((canonicalClaimSeq i ω : ℤ) - 2) < (u : ℤ) := by
      simpa using pos_biseasonalSurplus_iff_sum_sub_lt.mp (hsurv (2 * n) (by omega))
    rw [sum_Icc_canonicalClaimSeq_sub_two_even n ω] at hpos_2n; omega
  have hnull : P (biseasonalSurvivalEvent u 2 canonicalClaimSeq) = 0 := by
    have h := ae_iff.mp hae_not
    rwa [show {ω | ¬ ω ∉ biseasonalSurvivalEvent u 2 canonicalClaimSeq} =
      biseasonalSurvivalEvent u 2 canonicalClaimSeq by ext; exact not_not] at h
  rw [biseasonalSurvivalProb_def, measureReal_def, hnull, ENNReal.toReal_zero]

/-- When $\int m \, d(\mu_X * \mu_Y) = \infty$, $\varphi(\infty) = 0$ at $\kappa = 2$. -/
theorem biseasonalUltimateLimit_two_eq_zero_of_lintegral_eq_top
    (htop : (∫⁻ m : ℕ, (m : ENNReal) ∂(μX ∗ μY)) = ⊤) : biseasonalUltimateLimit μX μY 2 = 0 := by
  rw [biseasonalUltimateLimit_def]
  simp [biseasonalSurvivalProb_two_eq_zero_of_lintegral_eq_top htop]

/-- Dominated-convergence evaluation of $\lim_{v \to \infty} \sum_{k=0}^{v+4}
\varphi(k)\overline{S}(v + 4 - k) = \varphi(\infty) \cdot \mathbb{E}S$ for integrable $S$. -/
theorem tendsto_sum_biseasonalSurvivalProb_two_mul_natTail
    (hInt : Integrable (fun m : ℕ ↦ (m : ℝ)) (μX ∗ μY)) :
    Tendsto (fun v : ℕ ↦ ∑ k ∈ Finset.range (v + 5),
        biseasonalSurvivalProb μX μY 2 k * natTail (μX ∗ μY) (v + 4 - k))
      atTop (𝓝 (biseasonalUltimateLimit μX μY 2 * ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY))) := by
  let f : ℕ → ℕ → ℝ := fun v j ↦
    if j ≤ v + 4 then biseasonalSurvivalProb μX μY 2 (v + 4 - j) * natTail (μX ∗ μY) j else 0
  let g : ℕ → ℝ := fun j ↦ biseasonalUltimateLimit μX μY 2 * natTail (μX ∗ μY) j
  have hsum_bound : Summable (natTail (μX ∗ μY)) :=
    (summable_natTail_iff_integrable (μX ∗ μY)).mpr hInt
  have hpoint (j : ℕ) : Tendsto (fun v ↦ f v j) atTop (𝓝 (g j)) := by
    have hsub : Tendsto (fun v : ℕ ↦ v + 4 - j) atTop atTop :=
      tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr ⟨M + j, fun v hv ↦ by omega⟩
    refine (((tendsto_biseasonalSurvivalProb_atTop μX μY 2).comp hsub).mul_const _).congr' ?_
    filter_upwards [eventually_ge_atTop j] with v hv
    have hjv : j ≤ v + 4 := by omega
    simp only [f, hjv, ↓reduceIte, Function.comp_apply]
  have hbound : ∀ᶠ v in atTop, ∀ j : ℕ, ‖f v j‖ ≤ natTail (μX ∗ μY) j :=
    Filter.Eventually.of_forall fun v j ↦ by
      dsimp [f]; split_ifs with hj
      · rw [abs_of_nonneg (mul_nonneg (biseasonalSurvivalProb_nonneg μX μY 2 _)
          (natTail_nonneg (μX ∗ μY) j))]
        nlinarith [biseasonalSurvivalProb_le_one μX μY 2 (v + 4 - j), natTail_nonneg (μX ∗ μY) j]
      · rw [abs_zero]; exact natTail_nonneg (μX ∗ μY) j
  have htannery := tendsto_tsum_of_dominated_convergence hsum_bound hpoint hbound
  rw [show (∑' j : ℕ, g j) = biseasonalUltimateLimit μX μY 2 * ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY) by
    dsimp [g]; rw [tsum_mul_left, tsum_natTail_eq_integral hInt]] at htannery
  refine htannery.congr fun v ↦ ?_
  rw [tsum_eq_sum (s := Finset.range (v + 5)) fun j hj ↦ by
    rw [Finset.mem_range, not_lt] at hj; have hjv : ¬ j ≤ v + 4 := by omega
    simp only [f, hjv, ↓reduceIte]]
  refine Finset.sum_nbij' (fun j ↦ v + 4 - j) (fun k ↦ v + 4 - k)
    (fun j hj ↦ by rw [Finset.mem_range] at hj ⊢; omega)
    (fun k hk ↦ by rw [Finset.mem_range] at hk ⊢; omega)
    (fun j hj ↦ by rw [Finset.mem_range] at hj; omega)
    (fun k hk ↦ by rw [Finset.mem_range] at hk; omega) fun j hj ↦ by
      rw [Finset.mem_range] at hj; have hjv : j ≤ v + 4 := by omega
      simp only [f, hjv, ↓reduceIte]; rw [show v + 4 - (v + 4 - j) = j by omega]

end AsymptoticLimits

/-- Unconditional `ENNReal` tail-weighted convolution limit for arbitrary probability measures
`μX` and `μY` on `ℕ` (covering both $\mathbb{E}S < \infty$ and $\mathbb{E}S = \infty$). -/
theorem tendsto_ofReal_sum_biseasonalSurvivalProb_two_mul_natTail (μX μY : Measure ℕ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] :
    Tendsto
      (fun v : ℕ ↦ ENNReal.ofReal (∑ k ∈ Finset.range (v + 5),
        biseasonalSurvivalProb μX μY 2 k * natTail (μX ∗ μY) (v + 4 - k)))
      atTop (𝓝 (ENNReal.ofReal (biseasonalUltimateLimit μX μY 2) *
        ∫⁻ m : ℕ, (m : ENNReal) ∂(μX ∗ μY))) := by
  rcases eq_or_ne (∫⁻ m : ℕ, (m : ENNReal) ∂(μX ∗ μY)) ⊤ with htop | hne
  · simp_rw [biseasonalSurvivalProb_two_eq_zero_of_lintegral_eq_top htop, zero_mul,
      Finset.sum_const_zero, ENNReal.ofReal_zero,
      biseasonalUltimateLimit_two_eq_zero_of_lintegral_eq_top htop, ENNReal.ofReal_zero, zero_mul]
    exact tendsto_const_nhds
  · have hInt : Integrable (fun m : ℕ ↦ (m : ℝ)) (μX ∗ μY) :=
      (integrable_natCast_iff_lintegral_lt_top (μX ∗ μY)).mpr hne.lt_top
    have htend := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_sum_biseasonalSurvivalProb_two_mul_natTail hInt)
    rwa [ENNReal.ofReal_mul (biseasonalUltimateLimit_nonneg μX μY 2),
      ofReal_integral_natCast hInt] at htend

/-! ### Initial-value limit relations and survival lower bound at zero -/

/-- Algebraic rewrite of the initial-value linear combination from tails and convolution CDFs into
point masses: $\varphi(0) + (x_0 y_2 + y_0 + y_1)\varphi(1) + (x_0 y_1 + y_0)\varphi(2)
+ x_0 y_0 \varphi(3)$. -/
theorem initial_biseasonalSurvivalProb_pmf_form (μX μY : Measure ℕ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] :
    biseasonalSurvivalProb μX μY 2 0 +
      (natTail μX 2 * natPMF μY 0 + natTail μX 1 * natPMF μY 1) *
        biseasonalSurvivalProb μX μY 2 1 +
      natTail μX 1 * natPMF μY 0 * biseasonalSurvivalProb μX μY 2 2 +
      ∑ k ∈ Finset.Icc 1 3, biseasonalSurvivalProb μX μY 2 k * natCDF (μX ∗ μY) (3 - k) =
    biseasonalSurvivalProb μX μY 2 0 +
      (natPMF μX 0 * natPMF μY 2 + natPMF μY 0 + natPMF μY 1) * biseasonalSurvivalProb μX μY 2 1 +
      (natPMF μX 0 * natPMF μY 1 + natPMF μY 0) * biseasonalSurvivalProb μX μY 2 2 +
      natPMF μX 0 * natPMF μY 0 * biseasonalSurvivalProb μX μY 2 3 := by
  rw [sum_Icc_one_three]; dsimp
  rw [natTail_two μX, natTail_one μX, show natCDF (μX ∗ μY) 2 = natCDF (μX ∗ μY) (1 + 1) from rfl,
    natCDF_succ (μX ∗ μY) 1, show natCDF (μX ∗ μY) 1 = natCDF (μX ∗ μY) (0 + 1) from rfl,
    natCDF_succ (μX ∗ μY) 0, natCDF_zero (μX ∗ μY), natPMF_conv_zero μX μY, natPMF_conv_one μX μY,
    natPMF_conv_two μX μY]
  ring

section InitialConsequences
variable {μX μY : Measure ℕ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

/-- Passing to the limit $v \to \infty$ when $S = X + Y$ is integrable yields
$\varphi(0) + (\overline{X}(2) y_0 + \overline{X}(1) y_1)\varphi(1) + \overline{X}(1) y_0 \varphi(2)
+ \sum_{k=1}^3 \varphi(k) S(3 - k) = (4 - \mathbb{E}S)\varphi(\infty)$. -/
theorem initial_biseasonalSurvivalProb_eq_mul_ultimateLimit
    (hInt : Integrable (fun m : ℕ ↦ (m : ℝ)) (μX ∗ μY)) :
    biseasonalSurvivalProb μX μY 2 0 +
      (natTail μX 2 * natPMF μY 0 + natTail μX 1 * natPMF μY 1) *
        biseasonalSurvivalProb μX μY 2 1 +
      natTail μX 1 * natPMF μY 0 * biseasonalSurvivalProb μX μY 2 2 +
      ∑ k ∈ Finset.Icc 1 3, biseasonalSurvivalProb μX μY 2 k * natCDF (μX ∗ μY) (3 - k) =
    (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) * biseasonalUltimateLimit μX μY 2 := by
  let φ := biseasonalSurvivalProb μX μY 2
  let L := biseasonalUltimateLimit μX μY 2
  have hφ_shift (c : ℕ) : Tendsto (fun v : ℕ ↦ φ (v + c)) atTop (𝓝 L) :=
    (tendsto_biseasonalSurvivalProb_atTop μX μY 2).comp (tendsto_add_atTop_nat c)
  have hsum4 : Tendsto (fun v : ℕ ↦ ∑ u ∈ Finset.Icc (v + 1) (v + 4), φ u) atTop (𝓝 (4 * L)) := by
    have h4 : (fun v : ℕ ↦ ∑ u ∈ Finset.Icc (v + 1) (v + 4), φ u) =
        fun v : ℕ ↦ φ (v + 1) + φ (v + 2) + φ (v + 3) + φ (v + 4) := funext fun v ↦ by
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
    rw [h4, show (4 * L : ℝ) = L + L + L + L by ring]
    exact (((hφ_shift 1).add (hφ_shift 2)).add (hφ_shift 3)).add (hφ_shift 4)
  have hlhs := (tendsto_sum_biseasonalSurvivalProb_two_mul_natTail hInt).sub hsum4
  have hrhs_simp (v : ℕ) :
      ∑ k ∈ Finset.Icc 1 3, φ k * (natCDF (μX ∗ μY) (v + 4 - k) - natCDF (μX ∗ μY) (3 - k)) -
        ∑ k ∈ Finset.range 4, φ k * natCDF (μX ∗ μY) (v + 4 - k) =
      -φ 0 * natCDF (μX ∗ μY) (v + 4) - ∑ k ∈ Finset.Icc 1 3, φ k * natCDF (μX ∗ μY) (3 - k) := by
    rw [show Finset.range 4 = insert 0 (Finset.Icc 1 3) by decide,
      Finset.sum_insert (by decide : (0 : ℕ) ∉ Finset.Icc 1 3), Nat.sub_zero]
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]; ring
  have hS_lim := (tendsto_natCDF_atTop (μX ∗ μY)).comp (tendsto_add_atTop_nat 4)
  have hX3_lim : Tendsto (fun v : ℕ ↦ natCDF μX (v + 3) - natCDF μX 2) atTop (𝓝 (natTail μX 2)) :=
    natTail_def μX 2 ▸ ((tendsto_natCDF_atTop μX).comp (tendsto_add_atTop_nat 3)).sub
      tendsto_const_nhds
  have hX2_lim : Tendsto (fun v : ℕ ↦ natCDF μX (v + 2) - natCDF μX 1) atTop (𝓝 (natTail μX 1)) :=
    natTail_def μX 1 ▸ ((tendsto_natCDF_atTop μX).comp (tendsto_add_atTop_nat 2)).sub
      tendsto_const_nhds
  have hrhs :=
    (((((tendsto_const_nhds (x := -φ 0)).mul hS_lim).sub
      (tendsto_const_nhds (x := ∑ k ∈ Finset.Icc 1 3, φ k * natCDF (μX ∗ μY) (3 - k)))).sub
      (((hX3_lim.mul_const (natPMF μY 0)).add (hX2_lim.mul_const (natPMF μY 1))).mul_const
        (φ 1))).sub ((hX2_lim.mul_const (natPMF μY 0)).mul_const (φ 2))).congr
      (f₂ := fun v : ℕ ↦ ∑ k ∈ Finset.range (v + 5), φ k * natTail (μX ∗ μY) (v + 4 - k) -
        ∑ u ∈ Finset.Icc (v + 1) (v + 4), φ u) fun v ↦ by
      dsimp [φ]; rw [← hrhs_simp v, ← sum_biseasonalSurvivalProb_two_mul_natTail_sub_eq μX μY v]
  have heq := tendsto_nhds_unique hlhs hrhs
  dsimp [φ, L] at heq; linarith

/-- Point-mass form of `initial_biseasonalSurvivalProb_eq_mul_ultimateLimit` for integrable $S$. -/
theorem initial_biseasonalSurvivalProb_pmf_eq_mul_ultimateLimit
    (hInt : Integrable (fun m : ℕ ↦ (m : ℝ)) (μX ∗ μY)) :
    biseasonalSurvivalProb μX μY 2 0 +
      (natPMF μX 0 * natPMF μY 2 + natPMF μY 0 + natPMF μY 1) * biseasonalSurvivalProb μX μY 2 1 +
      (natPMF μX 0 * natPMF μY 1 + natPMF μY 0) * biseasonalSurvivalProb μX μY 2 2 +
      natPMF μX 0 * natPMF μY 0 * biseasonalSurvivalProb μX μY 2 3 =
    (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) * biseasonalUltimateLimit μX μY 2 := by
  rw [← initial_biseasonalSurvivalProb_pmf_form μX μY,
    initial_biseasonalSurvivalProb_eq_mul_ultimateLimit hInt]

/-- Under $\mathbb{E}S < 4$, $\varphi(0) + (\overline{X}(2) y_0 + \overline{X}(1) y_1)\varphi(1) +
\overline{X}(1) y_0 \varphi(2) + \sum_{k=1}^3 \varphi(k) S(3 - k) = 4 - \mathbb{E}S$. -/
theorem initial_biseasonalSurvivalProb_eq_four_sub_integral (hnet : HasNetProfitCondition μX μY) :
    biseasonalSurvivalProb μX μY 2 0 +
      (natTail μX 2 * natPMF μY 0 + natTail μX 1 * natPMF μY 1) *
        biseasonalSurvivalProb μX μY 2 1 +
      natTail μX 1 * natPMF μY 0 * biseasonalSurvivalProb μX μY 2 2 +
      ∑ k ∈ Finset.Icc 1 3, biseasonalSurvivalProb μX μY 2 k * natCDF (μX ∗ μY) (3 - k) =
    4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY) := by
  rw [initial_biseasonalSurvivalProb_eq_mul_ultimateLimit hnet.integrable,
    biseasonalUltimateLimit_two_eq_one hnet, mul_one]

/-- Point-mass form of `initial_biseasonalSurvivalProb_eq_four_sub_integral`. -/
theorem initial_biseasonalSurvivalProb_pmf_eq_four_sub_integral
    (hnet : HasNetProfitCondition μX μY) :
    biseasonalSurvivalProb μX μY 2 0 +
      (natPMF μX 0 * natPMF μY 2 + natPMF μY 0 + natPMF μY 1) * biseasonalSurvivalProb μX μY 2 1 +
      (natPMF μX 0 * natPMF μY 1 + natPMF μY 0) * biseasonalSurvivalProb μX μY 2 2 +
      natPMF μX 0 * natPMF μY 0 * biseasonalSurvivalProb μX μY 2 3 =
    4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY) := by
  rw [← initial_biseasonalSurvivalProb_pmf_form μX μY,
    initial_biseasonalSurvivalProb_eq_four_sub_integral hnet]

/-- Under $\mathbb{E}S < 4$, $1 - \mathbb{E}S \le \varphi(0)$. -/
theorem one_sub_integral_le_biseasonalSurvivalProb_zero (hnet : HasNetProfitCondition μX μY) :
    1 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY) ≤ biseasonalSurvivalProb μX μY 2 0 := by
  have heq := initial_biseasonalSurvivalProb_pmf_eq_four_sub_integral hnet
  have hx0 := natPMF_nonneg μX 0; have hy0 := natPMF_nonneg μY 0
  have hy1 := natPMF_nonneg μY 1; have hy2 := natPMF_nonneg μY 2
  have hy01 : natPMF μY 0 + natPMF μY 1 ≤ 1 := by
    simpa [Finset.sum_range_succ] using sum_range_natPMF_le_one μY 2
  have hy012 : natPMF μY 0 + natPMF μY 1 + natPMF μY 2 ≤ 1 := by
    simpa [Finset.sum_range_succ, add_assoc] using sum_range_natPMF_le_one μY 3
  have h1 := mul_le_of_le_one_right
    (by positivity : 0 ≤ natPMF μX 0 * natPMF μY 2 + natPMF μY 0 + natPMF μY 1)
    (biseasonalSurvivalProb_le_one μX μY 2 1)
  have h2 := mul_le_of_le_one_right (by positivity : 0 ≤ natPMF μX 0 * natPMF μY 1 + natPMF μY 0)
    (biseasonalSurvivalProb_le_one μX μY 2 2)
  have h3 := mul_le_of_le_one_right (by positivity : 0 ≤ natPMF μX 0 * natPMF μY 0)
    (biseasonalSurvivalProb_le_one μX μY 2 3)
  nlinarith [natPMF_le_one μX 0, natPMF_le_one μY 0]

end InitialConsequences

end Papers.arxiv_2104_14771
