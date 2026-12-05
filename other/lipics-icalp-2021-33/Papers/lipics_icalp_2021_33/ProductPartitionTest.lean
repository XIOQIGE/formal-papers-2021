module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Bogdanov and Gautam Prakriya, "Direct
   Sum and Partitionability Testing over General Groups", lipics-icalp-2021-33, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2021.33. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2021_33.ProductPartition
import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct Product (`⊗`) Partitionability Tester (Algorithm 4 & Theorem 3)

This module formalizes **Algorithm 4** and **Theorem 3** of Bogdanov–Prakriya (ICALP 2021):
an explicit non-adaptive one-sided tester for `k`-`⊗`-partitionability of functions
`f : (∀ i, D i) → (Fin k → R)` under arbitrary product distributions, with perfect completeness,
rejection probability at least `2/3` when `prodPartitionDist k μ f ≥ ε`, and query complexity
`O((n / ε) (log₂(n / ε) + 2)^2)`.
-/

public section

namespace Papers.lipics_icalp_2021_33

open Finset
open scoped BigOperators

section Algorithm4AndTheorem3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {D : ι → Type*} [∀ i, Fintype (D i)]
variable {R : Type*} {k : ℕ}

/-- Number of bucket rounds `R + 1` in Algorithm 4, where `R = ⌈log₂(60 n / ε)⌉`. -/
noncomputable def prodPartRounds (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.clog 2 ⌈(60 : ℝ) * (n : ℝ) / ε⌉₊

/-- Number of coordinate samples `m_r = 3 * ⌈20 (R + 1) n / (2^r ε)⌉` in round `r` of
Algorithm 4. -/
noncomputable def prodPartCoordSamples (n : ℕ) (ε : ℝ) (r : ℕ) : ℕ :=
  3 * ⌈(20 : ℝ) * ((prodPartRounds n ε + 1 : ℕ) : ℝ) * (n : ℝ) / (((2 : ℝ) ^ r) * ε)⌉₊

/-- Number of independent input pairs `t_r = 3 * 2^(r + 1)` queried per sampled coordinate in
round `r` of Algorithm 4. -/
def prodPartPairSamples (r : ℕ) : ℕ :=
  3 * 2 ^ (r + 1)

/-- Total non-adaptive query complexity of Algorithm 4: `2` oracle queries per sampled pair `(x, y)`
(`f(x)` and `f(y_{i} x)`), summed over all `r = 0, ..., R`. -/
noncomputable def prodPartTestQueries (n : ℕ) (ε : ℝ) : ℕ :=
  ∑ r ∈ Finset.range (prodPartRounds n ε + 1),
    2 * prodPartCoordSamples n ε r * prodPartPairSamples r

/-- Probability that testing coordinate `i` with `t` independent pairs `(x, y) ~ μ × μ` ACCEPTS
(i.e. does NOT find two pairs witnessing two distinct output coordinates `j ≠ j'` influenced by
`i`). Defined as the exact probability over `t` i.i.d. draws from `μ × μ`. -/
noncomputable def prodPartSingleCoordAcceptProb (μ : ∀ i, PMF (D i)) (i : ι) (t : ℕ)
    (f : (∀ i, D i) → (Fin k → R)) : ℝ := by
  classical
  let μ2 : PMF ((∀ l, D l) × (∀ l, D l)) :=
    (Cslib.Probability.PMF.pi μ).bind fun x ↦ (Cslib.Probability.PMF.pi μ).map fun y ↦ (x, y)
  exact ∑ s : Fin t → (∀ l, D l) × (∀ l, D l),
    if ¬ (∃ a b : Fin t, ∃ j₁ j₂ : Fin k, j₁ ≠ j₂ ∧
        f (s a).1 j₁ ≠ f (mix {i} (s a).2 (s a).1) j₁ ∧
        f (s b).1 j₂ ≠ f (mix {i} (s b).2 (s b).1) j₂) then
      (Cslib.Probability.PMF.pi (fun _ : Fin t ↦ μ2) s).toReal
    else 0

/-- Probability that round `r` of Algorithm 4 ACCEPTS (all `m_r` independently sampled uniform
coordinates `i ∈ ι` accept on their independent `t_r`-pair tests). -/
noncomputable def prodPartRoundAcceptProb (μ : ∀ i, PMF (D i)) (ε : ℝ) (r : ℕ)
    (f : (∀ i, D i) → (Fin k → R)) : ℝ :=
  ((1 / (Fintype.card ι : ℝ)) *
    ∑ i : ι, prodPartSingleCoordAcceptProb μ i (prodPartPairSamples r) f) ^
      prodPartCoordSamples (Fintype.card ι) ε r

/-- Rejection probability of Algorithm 4: `1 - ∏_{r=0}^R prodPartRoundAcceptProb μ ε r f`. -/
noncomputable def prodPartTestRejectProb (μ : ∀ i, PMF (D i)) (ε : ℝ)
    (f : (∀ i, D i) → (Fin k → R)) : ℝ :=
  1 - ∏ r ∈ Finset.range (prodPartRounds (Fintype.card ι) ε + 1),
    prodPartRoundAcceptProb μ ε r f

private theorem prodPartSingleCoordAcceptProb_nonneg (μ : ∀ i, PMF (D i)) (i : ι) (t : ℕ)
    (f : (∀ i, D i) → (Fin k → R)) :
    0 ≤ prodPartSingleCoordAcceptProb μ i t f := by
  classical
  unfold prodPartSingleCoordAcceptProb
  refine Finset.sum_nonneg fun _ _ ↦ ?_
  split_ifs <;> positivity

private theorem prodPartSingleCoordAcceptProb_le_one (μ : ∀ i, PMF (D i)) (i : ι) (t : ℕ)
    (f : (∀ i, D i) → (Fin k → R)) :
    prodPartSingleCoordAcceptProb μ i t f ≤ 1 := by
  classical
  unfold prodPartSingleCoordAcceptProb
  let μ2 : PMF ((∀ l, D l) × (∀ l, D l)) :=
    (Cslib.Probability.PMF.pi μ).bind fun x ↦ (Cslib.Probability.PMF.pi μ).map fun y ↦ (x, y)
  have hle :
      (∑ s : Fin t → (∀ l, D l) × (∀ l, D l),
        if ¬ (∃ a b : Fin t, ∃ j₁ j₂ : Fin k, j₁ ≠ j₂ ∧
            f (s a).1 j₁ ≠ f (mix {i} (s a).2 (s a).1) j₁ ∧
            f (s b).1 j₂ ≠ f (mix {i} (s b).2 (s b).1) j₂) then
          (Cslib.Probability.PMF.pi (fun _ : Fin t ↦ μ2) s).toReal
        else 0) ≤
      ∑ s : Fin t → (∀ l, D l) × (∀ l, D l),
        (Cslib.Probability.PMF.pi (fun _ : Fin t ↦ μ2) s).toReal := by
    refine Finset.sum_le_sum fun _ _ ↦ ?_
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  exact hle.trans_eq (sum_pi_toReal (fun _ : Fin t ↦ μ2))

private theorem prodPartRoundAcceptProb_nonneg (μ : ∀ i, PMF (D i)) (ε : ℝ) (r : ℕ)
    (f : (∀ i, D i) → (Fin k → R)) :
    0 ≤ prodPartRoundAcceptProb μ ε r f := by
  unfold prodPartRoundAcceptProb
  refine pow_nonneg (mul_nonneg (by positivity) ?_) _
  exact Finset.sum_nonneg fun i _ ↦ prodPartSingleCoordAcceptProb_nonneg μ i _ f

private theorem prodPartRoundAcceptProb_le_one [Nonempty ι] (μ : ∀ i, PMF (D i)) (ε : ℝ) (r : ℕ)
    (f : (∀ i, D i) → (Fin k → R)) :
    prodPartRoundAcceptProb μ ε r f ≤ 1 := by
  unfold prodPartRoundAcceptProb
  refine pow_le_one₀ (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ prodPartSingleCoordAcceptProb_nonneg μ i _ f)) ?_
  have hle : (∑ i : ι, prodPartSingleCoordAcceptProb μ i (prodPartPairSamples r) f) ≤
      (Fintype.card ι : ℝ) := by
    calc (∑ i : ι, prodPartSingleCoordAcceptProb μ i (prodPartPairSamples r) f)
        ≤ ∑ _i : ι, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ prodPartSingleCoordAcceptProb_le_one μ i _ f
      _ = (Fintype.card ι : ℝ) := by simp
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [one_div, inv_mul_le_iff₀ hpos, mul_one]
  exact hle

/-- **Algorithm 4 completeness**: every `k`-`⊗`-partitionable function is accepted with probability
`1` (rejection probability `0`). -/
theorem algorithm4_complete [Nonempty ι] (μ : ∀ i, PMF (D i)) (ε : ℝ)
    {f : (∀ i, D i) → (Fin k → R)} (hf : IsProdPartitionable k f) :
    prodPartTestRejectProb μ ε f = 0 := by
  classical
  rw [isProdPartitionable_iff] at hf
  rcases hf with ⟨assign, hpart⟩
  rw [isProdPartitionableWith_iff] at hpart
  rcases hpart with ⟨g, hg⟩
  have hsingle : ∀ (i : ι) (t : ℕ), prodPartSingleCoordAcceptProb μ i t f = 1 := by
    intro i t
    unfold prodPartSingleCoordAcceptProb
    let μ2 : PMF ((∀ l, D l) × (∀ l, D l)) :=
      (Cslib.Probability.PMF.pi μ).bind fun x ↦ (Cslib.Probability.PMF.pi μ).map fun y ↦ (x, y)
    have hno : ∀ (s : Fin t → (∀ l, D l) × (∀ l, D l)),
        ¬ (∃ a b : Fin t, ∃ j₁ j₂ : Fin k, j₁ ≠ j₂ ∧
            f (s a).1 j₁ ≠ f (mix {i} (s a).2 (s a).1) j₁ ∧
            f (s b).1 j₂ ≠ f (mix {i} (s b).2 (s b).1) j₂) := by
      rintro s ⟨a, b, j₁, j₂, hne_j, h1, h2⟩
      have hassign_eq : ∀ (x y : ∀ l, D l) (j : Fin k),
          f x j ≠ f (mix {i} y x) j → assign i = j := by
        intro x y j hne
        by_contra hneq
        apply hne
        rw [hg x j, hg (mix {i} y x) j]
        congr 1
        funext ⟨l, hl⟩
        have hli : l ≠ i := fun h ↦ hneq (h ▸ hl)
        simp [hli]
      exact hne_j ((hassign_eq _ _ j₁ h1).symm.trans (hassign_eq _ _ j₂ h2))
    simp only [hno, not_false_eq_true, ↓reduceIte]
    exact sum_pi_toReal (fun _ : Fin t ↦ μ2)
  have hround : ∀ r, prodPartRoundAcceptProb μ ε r f = 1 := by
    intro r
    unfold prodPartRoundAcceptProb
    simp_rw [hsingle]
    have hpos : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hpos]
  unfold prodPartTestRejectProb
  simp [hround]

/-- Helper: single-coordinate acceptance probability is bounded by
`(1 - Inf(i; f_P))^t + (1 - Inf(i; f_{Pᶜ}))^t` for any bipartition `(P, Pᶜ)` of `Fin k`. -/
private theorem singleCoordAcceptProb_le_bipartition (μ : ∀ i, PMF (D i)) (i : ι) (t : ℕ)
    (P : Finset (Fin k)) (f : (∀ i, D i) → (Fin k → R)) :
    prodPartSingleCoordAcceptProb μ i t f ≤
      (1 - coordInf μ i P f) ^ t + (1 - coordInf μ i Pᶜ f) ^ t := by
  classical
  unfold prodPartSingleCoordAcceptProb
  let μ2 : PMF ((∀ l, D l) × (∀ l, D l)) :=
    (Cslib.Probability.PMF.pi μ).bind fun x ↦ (Cslib.Probability.PMF.pi μ).map fun y ↦ (x, y)
  have hμ2_apply : ∀ (x y : ∀ l, D l),
      (μ2 (x, y)).toReal =
        (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal := by
    intro x y
    simp only [μ2, PMF.bind_apply, PMF.map_apply, tsum_fintype]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp [ENNReal.toReal_mul]
      · intro y' _ hne; simp [Prod.mk.injEq, hne.symm]
      · intro h; exact absurd (mem_univ y) h
    · intro x' _ hne
      simp [Prod.mk.injEq, hne.symm]
    · intro h; exact absurd (mem_univ x) h
  -- For any subset `T : Finset (Fin k)`, probability no sample in `Fin t` witnesses `T` equals
  -- `(1 - coordInf μ i T f) ^ t`.
  have hmiss : ∀ (T : Finset (Fin k)),
      (∑ s : Fin t → (∀ l, D l) × (∀ l, D l),
        if ∀ a : Fin t, ¬ ∃ j ∈ T, f (s a).1 j ≠ f (mix {i} (s a).2 (s a).1) j then
          (Cslib.Probability.PMF.pi (fun _ : Fin t ↦ μ2) s).toReal
        else 0) =
      (1 - coordInf μ i T f) ^ t := by
    intro T
    have h1 : ∀ s : Fin t → (∀ l, D l) × (∀ l, D l),
        (if ∀ a : Fin t, ¬ ∃ j ∈ T, f (s a).1 j ≠ f (mix {i} (s a).2 (s a).1) j then
          (Cslib.Probability.PMF.pi (fun _ : Fin t ↦ μ2) s).toReal
        else 0) =
        ∏ a : Fin t,
          if ¬ ∃ j ∈ T, f (s a).1 j ≠ f (mix {i} (s a).2 (s a).1) j then
            (μ2 (s a)).toReal
          else 0 := by
      intro s
      split_ifs with hall
      · simp only [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        simp only [hall a, not_false_eq_true, ↓reduceIte]
      · push Not at hall
        rcases hall with ⟨a₀, ha₀⟩
        symm
        refine Finset.prod_eq_zero (mem_univ a₀) ?_
        simp [ha₀]
    simp_rw [h1]
    have hps := (Fintype.prod_sum fun (_ : Fin t) (p : (∀ l, D l) × (∀ l, D l)) ↦
      if ¬ ∃ j ∈ T, f p.1 j ≠ f (mix {i} p.2 p.1) j then (μ2 p).toReal else 0).symm
    rw [hps, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Fintype.sum_prod_type]
    have hpair :
        (∑ x : ∀ l, D l, ∑ y : ∀ l, D l,
          if ¬ ∃ j ∈ T, f x j ≠ f (mix {i} y x) j then (μ2 (x, y)).toReal else 0) +
        coordInf μ i T f = 1 := by
      rw [coordInf_eq]
      rw [← Finset.sum_add_distrib]
      have hsum1 :
          (∑ x : ∀ l, D l,
            ((∑ y : ∀ l, D l,
              if ¬ ∃ j ∈ T, f x j ≠ f (mix {i} y x) j then (μ2 (x, y)).toReal else 0) +
            (∑ y : ∀ l, D l,
              if ∃ j ∈ T, f x j ≠ f (mix {i} y x) j then
                (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
              else 0))) =
          ∑ x : ∀ l, D l, ∑ y : ∀ l, D l,
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [hμ2_apply x y]
        by_cases h : ∃ j ∈ T, f x j ≠ f (mix {i} y x) j <;> simp [h]
      rw [hsum1]
      simp_rw [← Finset.mul_sum, sum_pi_toReal, mul_one]
      exact sum_pi_toReal μ
    linarith
  rw [← hmiss P, ← hmiss Pᶜ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  change (if ¬ (∃ a b : Fin t, ∃ j₁ j₂ : Fin k, j₁ ≠ j₂ ∧
        f (s a).1 j₁ ≠ f (mix {i} (s a).2 (s a).1) j₁ ∧
        f (s b).1 j₂ ≠ f (mix {i} (s b).2 (s b).1) j₂) then
      (Cslib.Probability.PMF.pi (fun _ : Fin t ↦ μ2) s).toReal else 0) ≤ _
  have hnn : 0 ≤ (Cslib.Probability.PMF.pi (fun _ : Fin t ↦ μ2) s).toReal :=
    ENNReal.toReal_nonneg
  by_cases hacc : ∃ a b : Fin t, ∃ j₁ j₂ : Fin k, j₁ ≠ j₂ ∧
      f (s a).1 j₁ ≠ f (mix {i} (s a).2 (s a).1) j₁ ∧
      f (s b).1 j₂ ≠ f (mix {i} (s b).2 (s b).1) j₂
  · simp only [hacc, not_true_eq_false, ↓reduceIte]
    split_ifs <;> linarith
  · simp only [hacc, not_false_eq_true, ↓reduceIte]
    have hor : (∀ a : Fin t, ¬ ∃ j ∈ P, f (s a).1 j ≠ f (mix {i} (s a).2 (s a).1) j) ∨
        (∀ b : Fin t, ¬ ∃ j ∈ Pᶜ, f (s b).1 j ≠ f (mix {i} (s b).2 (s b).1) j) := by
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨⟨a, j₁, hj₁, hne₁⟩, ⟨b, j₂, hj₂, hne₂⟩⟩
      have hne_j : j₁ ≠ j₂ := by
        intro heq
        subst heq
        exact (mem_compl.mp hj₂) hj₁
      exact hacc ⟨a, b, j₁, j₂, hne_j, hne₁, hne₂⟩
    split_ifs with hP hPc hPc'
    · linarith
    · linarith
    · linarith
    · exfalso
      rcases hor with h1 | h2
      · exact hP h1
      · exact hPc' h2

/-- Exponential inequality `(1 - x)^m ≤ exp (-m * x)` for `0 ≤ x ≤ 1`. -/
private theorem one_sub_pow_le_exp {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    (1 - x) ^ m ≤ Real.exp (-(m : ℝ) * x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpow := pow_le_pow_left₀ (by linarith) h1 m
  refine hpow.trans_eq ?_
  rw [← Real.exp_nat_mul]
  ring_nf

/-- Elementary numerical bound `3 * Real.exp (-3) ≤ 1 / 3` (since `e > 2.7`, `e^3 > 19 > 9`). -/
private theorem three_mul_exp_neg_three_le : (3 : ℝ) * Real.exp (-3) ≤ 1 / 3 := by
  have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3 : (9 : ℝ) < Real.exp 3 := by
    have h1 : (27 / 10 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h1
    norm_num at h1 ⊢
    linarith
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < Real.exp 3 := Real.exp_pos 3
  rw [show (3 : ℝ) * (Real.exp 3)⁻¹ = 3 / Real.exp 3 by ring, div_le_iff₀ hpos]
  linarith

/-- **Algorithm 4 soundness**: if `2 ≤ k`, `0 < ε ≤ 1`, and `prodPartitionDist k μ f ≥ ε`, then
Algorithm 4 rejects with probability at least `2 / 3`. -/
theorem algorithm4_sound [Nonempty ι] (hk : 2 ≤ k) (μ : ∀ i, PMF (D i))
    {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε ≤ 1) {f : (∀ i, D i) → (Fin k → R)}
    (hfar : ε ≤ prodPartitionDist k μ f) :
    (2 / 3 : ℝ) ≤ prodPartTestRejectProb μ ε f := by
  classical
  let n := Fintype.card ι
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨P, hL24⟩ := lemma24 hk μ f
  let M : ι → ℝ := fun i ↦ min (coordInf μ i (P i) f) (coordInf μ i (P i)ᶜ f)
  have hM_nn : ∀ i, 0 ≤ M i := fun i ↦ le_min (coordInf_nonneg μ i _ f) (coordInf_nonneg μ i _ f)
  have hM_le1 : ∀ i, M i ≤ 1 := fun i ↦ (min_le_left _ _).trans (coordInf_le_one μ i _ f)
  have hsumM : ε / 15 ≤ ∑ i : ι, M i := by linarith
  let R := prodPartRounds n ε
  have h2R : (60 : ℝ) * (n : ℝ) / ε ≤ (2 : ℝ) ^ R := by
    have hnat : ⌈(60 : ℝ) * (n : ℝ) / ε⌉₊ ≤ 2 ^ R :=
      Nat.le_pow_clog (by norm_num) _
    have h1 : (60 : ℝ) * (n : ℝ) / ε ≤ (⌈(60 : ℝ) * (n : ℝ) / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(60 : ℝ) * (n : ℝ) / ε⌉₊ : ℝ) ≤ ((2 ^ R : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h1.trans h2
  -- Bucket `A r = {i | 1 / 2^(r + 1) < M i ∧ M i ≤ 1 / 2^r}` for `r = 0, ..., R`.
  let A : ℕ → Finset ι := fun r ↦
    univ.filter fun i : ι ↦ (1 : ℝ) / (2 : ℝ) ^ (r + 1) < M i ∧ M i ≤ (1 : ℝ) / (2 : ℝ) ^ r
  -- Contribution of tiny coordinates `M i ≤ 1 / 2^(R + 1)` is at most `ε / 60`.
  let Small : Finset ι := univ.filter fun i : ι ↦ M i ≤ (1 : ℝ) / (2 : ℝ) ^ (R + 1)
  have hSmall_le : (∑ i ∈ Small, M i) ≤ ε / 60 := by
    have h1 : (∑ i ∈ Small, M i) ≤ ∑ _i ∈ Small, ((1 : ℝ) / (2 : ℝ) ^ (R + 1)) :=
      Finset.sum_le_sum fun i hi ↦ (mem_filter.mp hi).2
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hcard : (Small.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.card_le_univ Small)
    have h2 : (Small.card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (R + 1)) ≤
        (n : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (R + 1)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    have h3 : (n : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (R + 1)) ≤ ε / 60 := by
      have h2R_pos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
      have hmul : (60 : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ R * ε := (div_le_iff₀ hε0).mp h2R
      rw [pow_succ]
      rw [show (n : ℝ) * (1 / ((2 : ℝ) ^ R * 2)) = (n : ℝ) / ((2 : ℝ) ^ R * 2) by ring,
        div_le_iff₀ (by positivity)]
      linarith
    exact h1.trans (h2.trans h3)
  -- Every `i ∉ Small` falls into some `A r` with `r ≤ R`.
  have hcover : ∀ i : ι, i ∉ Small → ∃ r ∈ Finset.range (R + 1), i ∈ A r := by
    intro i hi
    have hgt : (1 : ℝ) / (2 : ℝ) ^ (R + 1) < M i := by
      simpa only [Small, mem_filter, mem_univ, true_and, not_le] using hi
    -- Let `r` be the largest index in `{0, ..., R}` with `M i ≤ 1 / 2^r`
    -- (exists since `M i ≤ 1 = 1/2^0`).
    let Good := (Finset.range (R + 1)).filter fun r ↦ M i ≤ (1 : ℝ) / (2 : ℝ) ^ r
    have hGne : Good.Nonempty := ⟨0, mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos R), by
      simpa using hM_le1 i⟩⟩
    let r₀ := Good.max' hGne
    have hr₀_mem : r₀ ∈ Good := Finset.max'_mem Good hGne
    have hr₀_range : r₀ ∈ Finset.range (R + 1) := (mem_filter.mp hr₀_mem).1
    have hr₀_le : M i ≤ (1 : ℝ) / (2 : ℝ) ^ r₀ := (mem_filter.mp hr₀_mem).2
    refine ⟨r₀, hr₀_range, mem_filter.mpr ⟨mem_univ i, ?_, hr₀_le⟩⟩
    by_cases htop : r₀ = R
    · rw [htop]; exact hgt
    · have hr1_range : r₀ + 1 ∈ Finset.range (R + 1) := by
        rw [Finset.mem_range] at hr₀_range ⊢; omega
      by_contra hle
      push Not at hle
      have hmem1 : r₀ + 1 ∈ Good := mem_filter.mpr ⟨hr1_range, hle⟩
      have hmax := Finset.le_max' Good (r₀ + 1) hmem1
      omega
  have hsum_buckets :
      ε / 20 ≤ ∑ r ∈ Finset.range (R + 1), ((A r).card : ℝ) / (2 : ℝ) ^ r := by
    have hsplit : (∑ i : ι, M i) = (∑ i ∈ Small, M i) + ∑ i ∈ Smallᶜ, M i := by
      rw [Finset.sum_add_sum_compl]
    have hcompl_ge : ε / 20 ≤ ∑ i ∈ Smallᶜ, M i := by linarith
    have hcompl_le :
        (∑ i ∈ Smallᶜ, M i) ≤
          ∑ r ∈ Finset.range (R + 1), ∑ i ∈ A r, M i := by
      have h1 : (∑ i ∈ Smallᶜ, M i) ≤
          ∑ i ∈ Smallᶜ, ∑ r ∈ Finset.range (R + 1), if i ∈ A r then M i else 0 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        obtain ⟨r₀, hr₀, hiA⟩ := hcover i (mem_compl.mp hi)
        calc M i = (if i ∈ A r₀ then M i else 0) := by simp [hiA]
          _ ≤ ∑ r ∈ Finset.range (R + 1), if i ∈ A r then M i else 0 :=
            Finset.single_le_sum (f := fun r ↦ if i ∈ A r then M i else 0)
              (fun r _ ↦ by split_ifs <;> [exact hM_nn i; exact le_rfl]) hr₀
      refine h1.trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ (mem_filter.mp hi).2)
        (fun i _ _ ↦ hM_nn i)
    have hbound_r : ∀ r ∈ Finset.range (R + 1),
        (∑ i ∈ A r, M i) ≤ ((A r).card : ℝ) / (2 : ℝ) ^ r := by
      intro r _
      calc (∑ i ∈ A r, M i) ≤ ∑ _i ∈ A r, ((1 : ℝ) / (2 : ℝ) ^ r) :=
            Finset.sum_le_sum fun i hi ↦ (mem_filter.mp hi).2.2
        _ = ((A r).card : ℝ) / (2 : ℝ) ^ r := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    exact hcompl_ge.trans (hcompl_le.trans (Finset.sum_le_sum hbound_r))
  -- Pigeonhole: there exists `ℓ ≤ R` with `(A ℓ).card / 2^ℓ ≥ ε / (20 * (R + 1))`.
  have hex_ell : ∃ ℓ ∈ Finset.range (R + 1),
      ε / (20 * ((R + 1 : ℕ) : ℝ)) ≤ ((A ℓ).card : ℝ) / (2 : ℝ) ^ ℓ := by
    by_contra hall
    push Not at hall
    have hlt : (∑ r ∈ Finset.range (R + 1), ((A r).card : ℝ) / (2 : ℝ) ^ r) <
        ∑ _r ∈ Finset.range (R + 1), (ε / (20 * ((R + 1 : ℕ) : ℝ))) :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos R)⟩ hall
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
    have hR1 : ((R + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero R)
    have hsimp : ((R + 1 : ℕ) : ℝ) * (ε / (20 * ((R + 1 : ℕ) : ℝ))) = ε / 20 := by
      field_simp
    linarith
  obtain ⟨ℓ, hℓ_range, hℓ_bound⟩ := hex_ell
  have hAℓ_pos : (0 : ℝ) < ((A ℓ).card : ℝ) := by
    have hpos : (0 : ℝ) < ε / (20 * ((R + 1 : ℕ) : ℝ)) := by positivity
    have h1 : (0 : ℝ) < ((A ℓ).card : ℝ) / (2 : ℝ) ^ ℓ := lt_of_lt_of_le hpos hℓ_bound
    exact (div_pos_iff_of_pos_right (by positivity)).mp h1
  -- For every `i ∈ A ℓ`, single-coordinate acceptance probability is `≤ 2 * exp (-3)`.
  have hgood_coord : ∀ i ∈ A ℓ,
      prodPartSingleCoordAcceptProb μ i (prodPartPairSamples ℓ) f ≤ 2 * Real.exp (-3) := by
    intro i hi
    have hMi : (1 : ℝ) / (2 : ℝ) ^ (ℓ + 1) < M i := (mem_filter.mp hi).2.1
    have hP1 : (1 : ℝ) / (2 : ℝ) ^ (ℓ + 1) ≤ coordInf μ i (P i) f :=
      le_of_lt (lt_of_lt_of_le hMi (min_le_left _ _))
    have hP2 : (1 : ℝ) / (2 : ℝ) ^ (ℓ + 1) ≤ coordInf μ i (P i)ᶜ f :=
      le_of_lt (lt_of_lt_of_le hMi (min_le_right _ _))
    have hbp := singleCoordAcceptProb_le_bipartition μ i (prodPartPairSamples ℓ) (P i) f
    have h1 : (1 - coordInf μ i (P i) f) ^ prodPartPairSamples ℓ ≤ Real.exp (-3) := by
      refine (one_sub_pow_le_exp (coordInf_le_one μ i (P i) f) _).trans ?_
      refine Real.exp_le_exp.mpr ?_
      have hprod : (3 : ℝ) ≤ (prodPartPairSamples ℓ : ℝ) * coordInf μ i (P i) f := by
        calc (3 : ℝ) = (prodPartPairSamples ℓ : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (ℓ + 1)) := by
              simp only [prodPartPairSamples, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
              field_simp
          _ ≤ (prodPartPairSamples ℓ : ℝ) * coordInf μ i (P i) f :=
              mul_le_mul_of_nonneg_left hP1 (by positivity)
      linarith
    have h2 : (1 - coordInf μ i (P i)ᶜ f) ^ prodPartPairSamples ℓ ≤ Real.exp (-3) := by
      refine (one_sub_pow_le_exp (coordInf_le_one μ i (P i)ᶜ f) _).trans ?_
      refine Real.exp_le_exp.mpr ?_
      have hprod : (3 : ℝ) ≤ (prodPartPairSamples ℓ : ℝ) * coordInf μ i (P i)ᶜ f := by
        calc (3 : ℝ) = (prodPartPairSamples ℓ : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (ℓ + 1)) := by
              simp only [prodPartPairSamples, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
              field_simp
          _ ≤ (prodPartPairSamples ℓ : ℝ) * coordInf μ i (P i)ᶜ f :=
              mul_le_mul_of_nonneg_left hP2 (by positivity)
      linarith
    linarith
  -- Bound the round-`ℓ` acceptance probability by `3 * exp (-3) ≤ 1 / 3`.
  have hround_acc : prodPartRoundAcceptProb μ ε ℓ f ≤ 3 * Real.exp (-3) := by
    unfold prodPartRoundAcceptProb
    set q := ((A ℓ).card : ℝ) / (n : ℝ)
    have hq_nn : 0 ≤ q := by positivity
    have hq_le1 : q ≤ 1 := by
      dsimp only [q]
      rw [div_le_one hn_pos]
      exact Nat.cast_le.mpr (Finset.card_le_univ _)
    -- Average single-coordinate acceptance probability is at most `(1 - q) + q * (2 * exp (-3))`.
    have havg_le :
        (1 / (n : ℝ)) * (∑ i : ι, prodPartSingleCoordAcceptProb μ i (prodPartPairSamples ℓ) f) ≤
          1 - q * (1 - 2 * Real.exp (-3)) := by
      have hsplit :
          (∑ i : ι, prodPartSingleCoordAcceptProb μ i (prodPartPairSamples ℓ) f) =
            (∑ i ∈ A ℓ, prodPartSingleCoordAcceptProb μ i (prodPartPairSamples ℓ) f) +
            ∑ i ∈ (A ℓ)ᶜ, prodPartSingleCoordAcceptProb μ i (prodPartPairSamples ℓ) f := by
        rw [Finset.sum_add_sum_compl]
      have h1 : (∑ i ∈ A ℓ, prodPartSingleCoordAcceptProb μ i (prodPartPairSamples ℓ) f) ≤
          ((A ℓ).card : ℝ) * (2 * Real.exp (-3)) := by
        calc _ ≤ ∑ _i ∈ A ℓ, (2 * Real.exp (-3)) := Finset.sum_le_sum hgood_coord
          _ = ((A ℓ).card : ℝ) * (2 * Real.exp (-3)) := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : (∑ i ∈ (A ℓ)ᶜ, prodPartSingleCoordAcceptProb μ i (prodPartPairSamples ℓ) f) ≤
          ((n : ℝ) - ((A ℓ).card : ℝ)) := by
        have hc : (((A ℓ)ᶜ).card : ℝ) = (n : ℝ) - ((A ℓ).card : ℝ) := by
          have hadd : (A ℓ).card + ((A ℓ)ᶜ).card = n := Finset.card_add_card_compl (A ℓ)
          have hcast : ((A ℓ).card : ℝ) + (((A ℓ)ᶜ).card : ℝ) = (n : ℝ) := by
            exact_mod_cast hadd
          linarith
        calc _ ≤ ∑ _i ∈ (A ℓ)ᶜ, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ prodPartSingleCoordAcceptProb_le_one μ i _ f
          _ = (((A ℓ)ᶜ).card : ℝ) := by simp
          _ = (n : ℝ) - ((A ℓ).card : ℝ) := hc
      rw [hsplit]
      have hsum_le :
          (∑ i ∈ A ℓ, prodPartSingleCoordAcceptProb μ i (prodPartPairSamples ℓ) f) +
            (∑ i ∈ (A ℓ)ᶜ, prodPartSingleCoordAcceptProb μ i (prodPartPairSamples ℓ) f) ≤
          (n : ℝ) * (1 - q * (1 - 2 * Real.exp (-3))) := by
        have hq_mul : (n : ℝ) * q = ((A ℓ).card : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
        have hrw : (n : ℝ) * (1 - q * (1 - 2 * Real.exp (-3))) =
            ((A ℓ).card : ℝ) * (2 * Real.exp (-3)) + ((n : ℝ) - ((A ℓ).card : ℝ)) := by
          calc (n : ℝ) * (1 - q * (1 - 2 * Real.exp (-3)))
              = (n : ℝ) - ((n : ℝ) * q) * (1 - 2 * Real.exp (-3)) := by ring
            _ = (n : ℝ) - ((A ℓ).card : ℝ) * (1 - 2 * Real.exp (-3)) := by rw [hq_mul]
            _ = ((A ℓ).card : ℝ) * (2 * Real.exp (-3)) + ((n : ℝ) - ((A ℓ).card : ℝ)) := by ring
        linarith
      rw [one_div, inv_mul_le_iff₀ hn_pos]
      exact hsum_le
    -- Also `prodPartCoordSamples n ε ℓ ≥ 3 / q`.
    have hm_ge : 3 / q ≤ (prodPartCoordSamples n ε ℓ : ℝ) := by
      have hceil : (20 : ℝ) * ((R + 1 : ℕ) : ℝ) * (n : ℝ) / (((2 : ℝ) ^ ℓ) * ε) ≤
          (⌈(20 : ℝ) * ((R + 1 : ℕ) : ℝ) * (n : ℝ) / (((2 : ℝ) ^ ℓ) * ε)⌉₊ : ℝ) :=
        Nat.le_ceil _
      have hq_ge : 1 / q ≤ (20 : ℝ) * ((R + 1 : ℕ) : ℝ) * (n : ℝ) / (((2 : ℝ) ^ ℓ) * ε) := by
        dsimp only [q]
        rw [one_div_div, div_le_div_iff₀ hAℓ_pos (by positivity)]
        have hcross : ε * (2 : ℝ) ^ ℓ ≤ ((A ℓ).card : ℝ) * (20 * ((R + 1 : ℕ) : ℝ)) := by
          have := (div_le_div_iff₀ (by positivity) (by positivity)).mp hℓ_bound
          linarith
        nlinarith
      have hcast : (prodPartCoordSamples n ε ℓ : ℝ) =
          3 * (⌈(20 : ℝ) * ((R + 1 : ℕ) : ℝ) * (n : ℝ) / (((2 : ℝ) ^ ℓ) * ε)⌉₊ : ℝ) := by
        simp [prodPartCoordSamples, R]
      have h3q : 3 / q = 3 * (1 / q) := by ring
      rw [hcast, h3q]
      linarith
    have hexp_bound :
        (1 - q * (1 - 2 * Real.exp (-3))) ^ prodPartCoordSamples n ε ℓ ≤
          3 * Real.exp (-3) := by
      have h2e : 2 * Real.exp (-3) ≤ 2 / 9 := by linarith [three_mul_exp_neg_three_le]
      have hinner_le1 : q * (1 - 2 * Real.exp (-3)) ≤ 1 := by
        have : 0 ≤ 2 * Real.exp (-3) := by positivity
        nlinarith
      have h1 := one_sub_pow_le_exp hinner_le1 (prodPartCoordSamples n ε ℓ)
      refine h1.trans ?_
      have hmq : (3 : ℝ) ≤ (prodPartCoordSamples n ε ℓ : ℝ) * q := by
        have hqpos : 0 < q := div_pos hAℓ_pos hn_pos
        exact (div_le_iff₀ hqpos).mp hm_ge
      have hexp1 : Real.exp (-(prodPartCoordSamples n ε ℓ : ℝ) *
          (q * (1 - 2 * Real.exp (-3)))) ≤ Real.exp (-7 / 3) := by
        refine Real.exp_le_exp.mpr ?_
        have h79 : (7 / 9 : ℝ) ≤ 1 - 2 * Real.exp (-3) := by linarith
        nlinarith
      refine hexp1.trans ?_
      -- Show `exp (-7/3) ≤ 3 * exp (-3)`, i.e. `exp (2/3) ≤ 3`.
      have he_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hexp23 : Real.exp (2 / 3) ≤ 3 := by
        have hlt : Real.exp (2 / 3) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
        linarith
      have hmul := mul_le_mul_of_nonneg_right hexp23 (Real.exp_pos (-3)).le
      refine (le_of_eq ?_).trans hmul
      rw [← Real.exp_add]
      norm_num
    have havg_nn : 0 ≤ (1 / (n : ℝ)) *
        (∑ i : ι, prodPartSingleCoordAcceptProb μ i (prodPartPairSamples ℓ) f) :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ prodPartSingleCoordAcceptProb_nonneg μ i _ f)
    exact (pow_le_pow_left₀ havg_nn havg_le _).trans hexp_bound
  -- Overall acceptance probability ≤ round-`ℓ` acceptance probability ≤ 3 * exp (-3) ≤ 1 / 3.
  have hprod_le :
      (∏ r ∈ Finset.range (R + 1), prodPartRoundAcceptProb μ ε r f) ≤
        prodPartRoundAcceptProb μ ε ℓ f := by
    rw [← Finset.mul_prod_erase _ _ hℓ_range]
    have hrest : (∏ r ∈ (Finset.range (R + 1)).erase ℓ, prodPartRoundAcceptProb μ ε r f) ≤ 1 := by
      have hgen : ∀ s : Finset ℕ, (∏ r ∈ s, prodPartRoundAcceptProb μ ε r f) ≤ 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have h1 := prodPartRoundAcceptProb_le_one μ ε a f
          have h0 := prodPartRoundAcceptProb_nonneg μ ε a f
          have hs0 : 0 ≤ ∏ r ∈ s, prodPartRoundAcceptProb μ ε r f :=
            Finset.prod_nonneg fun r _ ↦ prodPartRoundAcceptProb_nonneg μ ε r f
          nlinarith
      exact hgen _
    have hℓ_nn := prodPartRoundAcceptProb_nonneg μ ε ℓ f
    nlinarith
  unfold prodPartTestRejectProb
  have h3 := three_mul_exp_neg_three_le
  linarith

/-- Explicit query complexity upper bound for Algorithm 4:
`prodPartTestQueries n ε ≤ 14000 * (n / ε) * (Real.logb 2 (n / ε) + 2)^2` for all `n ≥ 1` and
`0 < ε ≤ 1`. -/
theorem algorithm4_query_bound {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (prodPartTestQueries n ε : ℝ) ≤
      14000 * ((n : ℝ) / ε) * (Real.logb 2 ((n : ℝ) / ε) + 2) ^ 2 := by
  let R := prodPartRounds n ε
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hne : (1 : ℝ) ≤ (n : ℝ) / ε := by
    rw [le_div_iff₀ hε0]; linarith
  -- Bound `2^R` and `R` in terms of `n / ε` and `log₂(n / ε)`.
  have hceil_lt : (⌈(60 : ℝ) * (n : ℝ) / ε⌉₊ : ℝ) ≤ 61 * ((n : ℝ) / ε) := by
    have h1 : (⌈(60 : ℝ) * (n : ℝ) / ε⌉₊ : ℝ) < (60 : ℝ) * (n : ℝ) / ε + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : (60 : ℝ) * (n : ℝ) / ε = 60 * ((n : ℝ) / ε) := by ring
    linarith
  have h2R_le : (2 : ℝ) ^ R ≤ 122 * ((n : ℝ) / ε) := by
    have hnat : 2 ^ R < 2 * ⌈(60 : ℝ) * (n : ℝ) / ε⌉₊ := by
      have hpos : 0 < ⌈(60 : ℝ) * (n : ℝ) / ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
      by_cases h1 : ⌈(60 : ℝ) * (n : ℝ) / ε⌉₊ ≤ 1
      · have heq : ⌈(60 : ℝ) * (n : ℝ) / ε⌉₊ = 1 := by omega
        simp [R, prodPartRounds, heq]
      · have hgt : 1 < ⌈(60 : ℝ) * (n : ℝ) / ε⌉₊ := by omega
        have hclog_pos : 0 < R := Nat.clog_pos (by norm_num) hgt
        have hprev : 2 ^ (R - 1) < ⌈(60 : ℝ) * (n : ℝ) / ε⌉₊ := by
          by_contra hle
          push Not at hle
          have hle' : R ≤ R - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
          omega
        have hpow : 2 ^ R = 2 * 2 ^ (R - 1) := by
          conv_lhs => rw [show R = (R - 1) + 1 by omega, pow_succ, mul_comm]
        omega
    have hcast : ((2 ^ R : ℕ) : ℝ) ≤ 2 * (⌈(60 : ℝ) * (n : ℝ) / ε⌉₊ : ℝ) := by
      exact_mod_cast le_of_lt hnat
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast.trans (by linarith)
  have hR_le : ((R + 1 : ℕ) : ℝ) ≤ 4 * (Real.logb 2 ((n : ℝ) / ε) + 2) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog : (R : ℝ) ≤ Real.logb 2 (122 * ((n : ℝ) / ε)) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
      exact h2R_le
    have hsplit : Real.logb 2 (122 * ((n : ℝ) / ε)) =
        Real.logb 2 122 + Real.logb 2 ((n : ℝ) / ε) :=
      Real.logb_mul (by norm_num) (by positivity)
    have h122 : Real.logb 2 122 ≤ 7 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
      norm_num
    have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) / ε) :=
      Real.logb_nonneg (by norm_num) hne
    push_cast
    linarith
  -- Sum the queries over `r = 0, ..., R`.
  have hterm : ∀ r ∈ Finset.range (R + 1),
      ((2 * prodPartCoordSamples n ε r * prodPartPairSamples r : ℕ) : ℝ) ≤
        720 * ((R + 1 : ℕ) : ℝ) * ((n : ℝ) / ε) + 36 * (2 : ℝ) ^ r := by
    intro r _
    have hceil :
        (⌈(20 : ℝ) * ((R + 1 : ℕ) : ℝ) * (n : ℝ) / (((2 : ℝ) ^ r) * ε)⌉₊ : ℝ) ≤
          (20 : ℝ) * ((R + 1 : ℕ) : ℝ) * (n : ℝ) / (((2 : ℝ) ^ r) * ε) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hcast :
        ((2 * prodPartCoordSamples n ε r * prodPartPairSamples r : ℕ) : ℝ) =
          36 * (2 : ℝ) ^ r *
            (⌈(20 : ℝ) * ((R + 1 : ℕ) : ℝ) * (n : ℝ) / (((2 : ℝ) ^ r) * ε)⌉₊ : ℝ) := by
      simp only [prodPartCoordSamples, prodPartPairSamples, R, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      ring
    rw [hcast]
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hmul := mul_le_mul_of_nonneg_left hceil (show (0 : ℝ) ≤ 36 * (2 : ℝ) ^ r by positivity)
    refine hmul.trans_eq ?_
    field_simp
    ring
  have hsum_pow : (∑ r ∈ Finset.range (R + 1), (2 : ℝ) ^ r) ≤ 2 * (2 : ℝ) ^ R := by
    have hg := geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) (R + 1)
    rw [hg]
    have : (2 : ℝ) ^ (R + 1) = 2 * (2 : ℝ) ^ R := by rw [pow_succ, mul_comm]
    linarith
  have htot : (prodPartTestQueries n ε : ℝ) ≤
      720 * ((R + 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) / ε) + 72 * (2 : ℝ) ^ R := by
    unfold prodPartTestQueries
    rw [Nat.cast_sum]
    calc (∑ r ∈ Finset.range (R + 1),
            ((2 * prodPartCoordSamples n ε r * prodPartPairSamples r : ℕ) : ℝ))
        ≤ ∑ r ∈ Finset.range (R + 1),
            (720 * ((R + 1 : ℕ) : ℝ) * ((n : ℝ) / ε) + 36 * (2 : ℝ) ^ r) :=
          Finset.sum_le_sum hterm
      _ = ((R + 1 : ℕ) : ℝ) * (720 * ((R + 1 : ℕ) : ℝ) * ((n : ℝ) / ε)) +
            36 * ∑ r ∈ Finset.range (R + 1), (2 : ℝ) ^ r := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum]
      _ ≤ 720 * ((R + 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) / ε) + 72 * (2 : ℝ) ^ R := by
          nlinarith
  have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) / ε) := Real.logb_nonneg (by norm_num) hne
  have hsq : ((R + 1 : ℕ) : ℝ) ^ 2 ≤ 16 * (Real.logb 2 ((n : ℝ) / ε) + 2) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hR_le 2
    nlinarith
  have h4le : (4 : ℝ) ≤ (Real.logb 2 ((n : ℝ) / ε) + 2) ^ 2 := by nlinarith
  have hterm1 : 720 * ((R + 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) / ε) ≤
      11520 * ((n : ℝ) / ε) * (Real.logb 2 ((n : ℝ) / ε) + 2) ^ 2 := by nlinarith
  have hterm2 : 72 * (2 : ℝ) ^ R ≤
      2200 * ((n : ℝ) / ε) * (Real.logb 2 ((n : ℝ) / ε) + 2) ^ 2 := by nlinarith
  linarith

/-- **Theorem 3 (Direct Product Partitionability Testing)**: Algorithm 4 is a one-sided non-adaptive
tester for `k`-`⊗`-partitionability (`2 ≤ k`) over arbitrary finite product domains `(D, μ)`:
1. **Perfect completeness**: if `f` is `k`-`⊗`-partitionable, it rejects with probability `0`.
2. **Soundness**: if `prodPartitionDist k μ f ≥ ε` (`0 < ε ≤ 1`), it rejects with probability
   at least `2 / 3` (one-sided error `≤ 1 / 3`).
3. **Query complexity**: total non-adaptive oracle queries are
   `O((n / ε) (log₂(n / ε) + 2)^2)` (with explicit constant `14000`). -/
theorem theorem3 [Nonempty ι] (hk : 2 ≤ k) (μ : ∀ i, PMF (D i))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (∀ f : (∀ i, D i) → (Fin k → R),
      IsProdPartitionable k f → prodPartTestRejectProb μ ε f = 0) ∧
    (∀ f : (∀ i, D i) → (Fin k → R),
      ε ≤ prodPartitionDist k μ f → (2 / 3 : ℝ) ≤ prodPartTestRejectProb μ ε f) ∧
    (prodPartTestQueries (Fintype.card ι) ε : ℝ) ≤
      14000 * ((Fintype.card ι : ℝ) / ε) *
        (Real.logb 2 ((Fintype.card ι : ℝ) / ε) + 2) ^ 2 :=
  ⟨fun _ hf ↦ algorithm4_complete μ ε hf,
   fun _ hfar ↦ algorithm4_sound hk μ hε0 hε1 hfar,
   algorithm4_query_bound Fintype.card_pos hε0 hε1⟩

end Algorithm4AndTheorem3

end Papers.lipics_icalp_2021_33
