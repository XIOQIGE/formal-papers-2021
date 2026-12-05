module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Machiel van Frankenhuijsen, Clayton Moore
   Williams, "The Fractal Dimension of Product Sets", arXiv:2102.13050 (v2),
   https://arxiv.org/abs/2102.13050. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13050.NonstandardMinkowski

import Mathlib.Data.Nat.Log

/-!
# Shift and Scale-Sequence Dependence of Nonstandard Minkowski Dimension

Formalizes supplementary non-invariance examples for `limUnder` and `nonstdMinkowskiDim`
under index shifts and scale-sequence changes, retained from `arXiv:2102.13050v1` (with related
shift and scale-freedom remarks at lines 349 and 434 of compiled `arXiv:2102.13050v2` `main.tex`).

## Main declarations

* `limUnder_neg_one_pow_ne_shift`, `limUnder_shift_counterexample`,
  `nonstdMinkowskiDim_sequence_dependence`

## Source correspondence

* `main.tex` (`arXiv:2102.13050v2` remarks at lines 349 and 434;
  full constructions retained from `arXiv:2102.13050v1`):
  `limUnder_neg_one_pow_ne_shift`, `limUnder_shift_counterexample`,
  `nonstdMinkowskiDim_sequence_dependence`
-/

@[expose] public section

namespace Papers.arxiv_2102_13050

open Bornology Filter Set
open scoped NNReal Topology

/-! ### Non-Invariance Under Index Shifts and Scale-Sequence Selection -/

section NonInvarianceCounterexamples

/-- Along every ultrafilter `Q` on `ℕ`, the alternating sequence `a n = (-1 : ℝ) ^ n` has a
different `Q`-limit from its unit shift `n ↦ a (n + 1)`. -/
theorem limUnder_neg_one_pow_ne_shift (Q : Ultrafilter ℕ) :
    (Q : Filter ℕ).limUnder (fun n : ℕ ↦ (-1 : ℝ) ^ n) ≠
      (Q : Filter ℕ).limUnder (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1)) := by
  rcases Q.mem_or_compl_mem {n : ℕ | Even n} with heven | hodd
  · have h1 : (Q : Filter ℕ).limUnder (fun n : ℕ ↦ (-1 : ℝ) ^ n) = 1 := by
      have hev : ∀ᶠ n in (Q : Filter ℕ), (-1 : ℝ) ^ n = 1 := by
        filter_upwards [heven] with n hn
        exact hn.neg_one_pow
      rw [limUnder_congr_eventually hev]
      exact tendsto_const_nhds.limUnder_eq
    have h2 : (Q : Filter ℕ).limUnder (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1)) = -1 := by
      have hev : ∀ᶠ n in (Q : Filter ℕ), (-1 : ℝ) ^ (n + 1) = -1 := by
        filter_upwards [heven] with n hn
        rw [pow_succ, hn.neg_one_pow, one_mul]
      rw [limUnder_congr_eventually hev]
      exact tendsto_const_nhds.limUnder_eq
    rw [h1, h2]
    norm_num
  · have h1 : (Q : Filter ℕ).limUnder (fun n : ℕ ↦ (-1 : ℝ) ^ n) = -1 := by
      have hev : ∀ᶠ n in (Q : Filter ℕ), (-1 : ℝ) ^ n = -1 := by
        filter_upwards [hodd] with n hn
        exact (Nat.not_even_iff_odd.mp hn).neg_one_pow
      rw [limUnder_congr_eventually hev]
      exact tendsto_const_nhds.limUnder_eq
    have h2 : (Q : Filter ℕ).limUnder (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1)) = 1 := by
      have hev : ∀ᶠ n in (Q : Filter ℕ), (-1 : ℝ) ^ (n + 1) = 1 := by
        filter_upwards [hodd] with n hn
        rw [pow_succ, (Nat.not_even_iff_odd.mp hn).neg_one_pow]
        ring
      rw [limUnder_congr_eventually hev]
      exact tendsto_const_nhds.limUnder_eq
    rw [h1, h2]
    norm_num

/-- Non-shift-invariance of the ultrafilter limit: for `a n = (-1 : ℝ) ^ n`, there exists a free
ultrafilter `Q` on `ℕ` such that the `Q`-limit of `a` differs from the `Q`-limit of the shifted
sequence `n ↦ a (n + 1)`. -/
theorem limUnder_shift_counterexample :
    let a : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n
    ∃ Q : Ultrafilter ℕ, Q.IsFree ∧
      (Q : Filter ℕ).limUnder a ≠ (Q : Filter ℕ).limUnder (fun n ↦ a (n + 1)) :=
  ⟨Filter.hyperfilter ℕ, Ultrafilter.isFree_hyperfilter ℕ,
    limUnder_neg_one_pow_ne_shift (Filter.hyperfilter ℕ)⟩

private noncomputable def dyadicBitSum (F : Finset ℕ) : ℝ :=
  ∑ i ∈ F, ((1 / 2 : ℝ) ^ (i + 1))

private lemma dyadicBitSum_nonneg (F : Finset ℕ) : 0 ≤ dyadicBitSum F :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma sum_range_half_pow (N : ℕ) :
    ∑ i ∈ Finset.range N, ((1 / 2 : ℝ) ^ (i + 1)) = 1 - (1 / 2 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

private lemma dyadicBitSum_lt_one (F : Finset ℕ) : dyadicBitSum F < 1 := by
  let N : ℕ := F.sup id + 1
  have hsub : F ⊆ Finset.range N := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have hle : dyadicBitSum F ≤ ∑ i ∈ Finset.range N, ((1 / 2 : ℝ) ^ (i + 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  rw [sum_range_half_pow N] at hle
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ N := by positivity
  linarith

private lemma sum_range_two_pow (k : ℕ) : ∑ j ∈ Finset.range k, 2 ^ j = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 zero_lt_two
      omega

private lemma sum_two_pow_inj {H₁ H₂ : Finset ℕ}
    (h : ∑ j ∈ H₁, 2 ^ j = ∑ j ∈ H₂, 2 ^ j) : H₁ = H₂ := by
  classical
  by_contra hne
  have hsymm_ne : (symmDiff H₁ H₂).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (symmDiff_eq_bot.not.mpr hne)
  let k : ℕ := (symmDiff H₁ H₂).max' hsymm_ne
  have hk_mem : k ∈ symmDiff H₁ H₂ := Finset.max'_mem _ hsymm_ne
  have hgt_iff : ∀ j : ℕ, k < j → (j ∈ H₁ ↔ j ∈ H₂) := fun j hj ↦ by
    by_contra hj_iff
    have hj_symm : j ∈ symmDiff H₁ H₂ := by
      rw [Finset.mem_symmDiff]
      tauto
    have hj_le : j ≤ k := Finset.le_max' _ j hj_symm
    omega
  have hhi_eq : H₁.filter (k < ·) = H₂.filter (k < ·) := by
    ext j
    simp only [Finset.mem_filter]
    exact and_congr_left fun hj ↦ hgt_iff j hj
  have hsplit : ∀ H : Finset ℕ,
      ∑ j ∈ H, 2 ^ j = (∑ j ∈ H with j ≤ k, 2 ^ j) + (∑ j ∈ H with k < j, 2 ^ j) := fun H ↦ by
    have hnot : H.filter (¬ · ≤ k) = H.filter (k < ·) := by
      ext j; simp only [Finset.mem_filter, not_le]
    rw [← hnot, Finset.sum_filter_add_sum_filter_not]
  have hlo_sum : (∑ j ∈ H₁ with j ≤ k, 2 ^ j) = ∑ j ∈ H₂ with j ≤ k, 2 ^ j := by
    have h1 := hsplit H₁
    have h2 := hsplit H₂
    rw [hhi_eq] at h1
    omega
  have hcontradict : ∀ {A B : Finset ℕ}, k ∈ A → k ∉ B →
      (∑ j ∈ A with j ≤ k, 2 ^ j) ≠ ∑ j ∈ B with j ≤ k, 2 ^ j := by
    intro A B hkA hkB heq
    have hge : 2 ^ k ≤ ∑ j ∈ A with j ≤ k, 2 ^ j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨hkA, le_rfl⟩)
    have hsub : B.filter (· ≤ k) ⊆ Finset.range k := fun j hj ↦ by
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_range]
      exact lt_of_le_of_ne hj.2 fun hjk ↦ hkB (hjk ▸ hj.1)
    have hle : (∑ j ∈ B with j ≤ k, 2 ^ j) ≤ ∑ j ∈ Finset.range k, 2 ^ j :=
      Finset.sum_le_sum_of_subset hsub
    rw [sum_range_two_pow k] at hle
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 zero_lt_two
    omega
  rw [Finset.mem_symmDiff] at hk_mem
  rcases hk_mem with ⟨hk1, hk2⟩ | ⟨hk2, hk1⟩
  · exact hcontradict hk1 hk2 hlo_sum
  · exact hcontradict hk2 hk1 hlo_sum.symm

private lemma floor_dyadicBitSum_mul_two_pow (F : Finset ℕ) (m : ℕ) :
    ⌊dyadicBitSum F * (2 : ℝ) ^ (m : ℤ)⌋ =
      ((∑ i ∈ F with i < m, 2 ^ (m - 1 - i) : ℕ) : ℤ) := by
  rw [zpow_natCast]
  have hsplit : dyadicBitSum F * (2 : ℝ) ^ m =
      (∑ i ∈ F with i < m, ((1 / 2 : ℝ) ^ (i + 1) * (2 : ℝ) ^ m)) +
        (∑ i ∈ F with ¬ i < m, ((1 / 2 : ℝ) ^ (i + 1) * (2 : ℝ) ^ m)) := by
    rw [dyadicBitSum, ← Finset.sum_filter_add_sum_filter_not F (· < m), add_mul,
      Finset.sum_mul, Finset.sum_mul]
  have hlo : (∑ i ∈ F with i < m, ((1 / 2 : ℝ) ^ (i + 1) * (2 : ℝ) ^ m)) =
      ((∑ i ∈ F with i < m, 2 ^ (m - 1 - i) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i < m := (Finset.mem_filter.mp hi).2
    have hexp : (i + 1) + (m - 1 - i) = m := by omega
    have hm_pow : (2 : ℝ) ^ m = (2 : ℝ) ^ (i + 1) * (2 : ℝ) ^ (m - 1 - i) := by
      rw [← pow_add, hexp]
    rw [hm_pow, ← mul_assoc, ← mul_pow, Nat.cast_pow, Nat.cast_ofNat]
    norm_num
  have hhi_term : ∀ i ∈ F.filter (¬ · < m),
      (1 / 2 : ℝ) ^ (i + 1) * (2 : ℝ) ^ m = (1 / 2 : ℝ) ^ (i - m + 1) := fun i hi ↦ by
    have hmi : m ≤ i := not_lt.mp (Finset.mem_filter.mp hi).2
    have hexp : m + (i - m + 1) = i + 1 := by omega
    rw [← hexp, pow_add, mul_comm ((1 / 2 : ℝ) ^ m), mul_assoc, ← mul_pow]
    norm_num
  have hhi_eq : (∑ i ∈ F with ¬ i < m, ((1 / 2 : ℝ) ^ (i + 1) * (2 : ℝ) ^ m)) =
      dyadicBitSum ((F.filter (¬ · < m)).image (· - m)) := by
    rw [Finset.sum_congr rfl hhi_term, dyadicBitSum, Finset.sum_image]
    intro a ha b hb hab
    have hma : m ≤ a := not_lt.mp (Finset.mem_filter.mp ha).2
    have hmb : m ≤ b := not_lt.mp (Finset.mem_filter.mp hb).2
    dsimp at hab
    omega
  have hhi_nonneg : 0 ≤ dyadicBitSum ((F.filter (¬ · < m)).image (· - m)) :=
    dyadicBitSum_nonneg _
  have hhi_lt : dyadicBitSum ((F.filter (¬ · < m)).image (· - m)) < 1 :=
    dyadicBitSum_lt_one _
  rw [hsplit, hlo, hhi_eq]
  refine Int.floor_eq_iff.mpr ?_
  push_cast
  exact ⟨by linarith, by linarith⟩

private def gapPred (i : ℕ) : Bool :=
  decide (Nat.sqrt (Nat.log 2 i) % 2 = 1)

private lemma sqrt_log_eq_pred_of_mem_block {s i : ℕ} (hs : 1 ≤ s)
    (hlo : 2 ^ ((s - 1) ^ 2) ≤ i) (hhi : i < 2 ^ (s ^ 2)) :
    Nat.sqrt (Nat.log 2 i) = s - 1 := by
  have hi_pos : 0 < i := lt_of_lt_of_le (by positivity) hlo
  have hlog_lo : (s - 1) ^ 2 ≤ Nat.log 2 i := Nat.le_log_of_pow_le one_lt_two hlo
  have hlog_hi : Nat.log 2 i < s ^ 2 :=
    (Nat.log_lt_iff_lt_pow one_lt_two hi_pos.ne').mpr hhi
  have hsq1 : (s - 1) * (s - 1) ≤ Nat.log 2 i := by simpa [sq] using hlog_lo
  have hsq2 : Nat.log 2 i < s * s := by simpa [sq] using hlog_hi
  have h1 : s - 1 ≤ Nat.sqrt (Nat.log 2 i) := Nat.le_sqrt.mpr hsq1
  have h2 : Nat.sqrt (Nat.log 2 i) < s := Nat.sqrt_lt.mpr hsq2
  omega

private def gapSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | ∃ F : Finset ℕ, (∀ i ∈ F, gapPred i = true) ∧
    x = WithLp.toLp 2 (fun _ ↦ dyadicBitSum F)}

private lemma isBounded_gapSet : Bornology.IsBounded gapSet := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1)))
    (r := 1)).subset fun x hx ↦ ?_
  obtain ⟨F, _, rfl⟩ := hx
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_one.mpr ?_
  have h0 := dyadicBitSum_nonneg F
  have h1 := (dyadicBitSum_lt_one F).le
  simp only [Fin.sum_univ_one, Real.norm_of_nonneg h0]
  nlinarith

private lemma nonempty_gapSet : gapSet.Nonempty :=
  ⟨WithLp.toLp 2 (fun _ ↦ dyadicBitSum ∅), ∅, by simp, rfl⟩

private lemma dyadicCoverNumber_gapSet_two_pow (m : ℕ) :
    dyadicCoverNumber gapSet ((2 : ℝ) ^ (-(m : ℤ))) =
      2 ^ ((Finset.range m).filter (fun i ↦ gapPred i = true)).card := by
  have hscale : dyadicScale ((2 : ℝ) ^ (-(m : ℤ))) = (m : ℤ) := by
    refine (dyadicScale_eq_iff (by positivity)).mpr ⟨?_, le_rfl⟩
    exact zpow_lt_zpow_right₀ one_lt_two (by omega)
  rw [dyadicCoverNumber_eq_ncard_image_dyadicIndex isBounded_gapSet, hscale]
  let Sm : Finset ℕ := (Finset.range m).filter (fun i ↦ gapPred i = true)
  let code : Finset ℕ → (Fin 1 → ℤ) :=
    fun G _ ↦ ((∑ i ∈ G, 2 ^ (m - 1 - i) : ℕ) : ℤ)
  have himg_eq : dyadicIndex (m : ℤ) '' gapSet = ↑(Sm.powerset.image code) := by
    ext q
    simp only [Set.mem_image, Finset.coe_image, Finset.mem_coe, Finset.mem_powerset]
    constructor
    · rintro ⟨_, ⟨F, hF, rfl⟩, rfl⟩
      refine ⟨F.filter (· < m), ?_, ?_⟩
      · intro i hi
        rw [Finset.mem_filter] at hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi.2, hF i hi.1⟩
      · ext j
        rw [Fin.eq_zero j, dyadicIndex_apply]
        exact (floor_dyadicBitSum_mul_two_pow F m).symm
    · rintro ⟨G, hG, rfl⟩
      have hG_pred : ∀ i ∈ G, gapPred i = true :=
        fun i hi ↦ (Finset.mem_filter.mp (hG hi)).2
      have hG_lt : ∀ i ∈ G, i < m :=
        fun i hi ↦ Finset.mem_range.mp (Finset.mem_filter.mp (hG hi)).1
      have hG_filt : G.filter (· < m) = G :=
        Finset.filter_true_of_mem fun i hi ↦ hG_lt i hi
      refine ⟨WithLp.toLp 2 (fun _ ↦ dyadicBitSum G), ⟨G, hG_pred, rfl⟩, ?_⟩
      ext j
      rw [Fin.eq_zero j, dyadicIndex_apply, floor_dyadicBitSum_mul_two_pow G m, hG_filt]
  have hcode_inj : Set.InjOn code ↑Sm.powerset := by
    intro G₁ hG₁ G₂ hG₂ heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hG₁ hG₂
    have hG₁_lt : ∀ i ∈ G₁, i < m :=
      fun i hi ↦ Finset.mem_range.mp (Finset.mem_filter.mp (hG₁ hi)).1
    have hG₂_lt : ∀ i ∈ G₂, i < m :=
      fun i hi ↦ Finset.mem_range.mp (Finset.mem_filter.mp (hG₂ hi)).1
    have hsum_eq : (∑ i ∈ G₁, 2 ^ (m - 1 - i)) = ∑ i ∈ G₂, 2 ^ (m - 1 - i) := by
      have h0 := congrFun heq 0
      exact Int.ofNat.inj h0
    let rev : ℕ → ℕ := fun i ↦ m - 1 - i
    have hrev1 : (∑ j ∈ G₁.image rev, 2 ^ j) = ∑ i ∈ G₁, 2 ^ (m - 1 - i) := by
      rw [Finset.sum_image]
      intro a ha b hb hab
      have ha_lt := hG₁_lt a ha
      have hb_lt := hG₁_lt b hb
      dsimp [rev] at hab
      omega
    have hrev2 : (∑ j ∈ G₂.image rev, 2 ^ j) = ∑ i ∈ G₂, 2 ^ (m - 1 - i) := by
      rw [Finset.sum_image]
      intro a ha b hb hab
      have ha_lt := hG₂_lt a ha
      have hb_lt := hG₂_lt b hb
      dsimp [rev] at hab
      omega
    have himg_rev : G₁.image rev = G₂.image rev :=
      sum_two_pow_inj (hrev1.trans (hsum_eq.trans hrev2.symm))
    ext i
    constructor
    · intro hi
      have hmem : rev i ∈ G₂.image rev := himg_rev ▸ Finset.mem_image_of_mem rev hi
      obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hmem
      have hi_lt := hG₁_lt i hi
      have hj_lt := hG₂_lt j hj
      have hij : j = i := by dsimp [rev] at hj_eq; omega
      exact hij ▸ hj
    · intro hi
      have hmem : rev i ∈ G₁.image rev := himg_rev.symm ▸ Finset.mem_image_of_mem rev hi
      obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hmem
      have hi_lt := hG₂_lt i hi
      have hj_lt := hG₁_lt j hj
      have hij : j = i := by dsimp [rev] at hj_eq; omega
      exact hij ▸ hj
  rw [himg_eq, Set.ncard_coe_finset, Finset.card_image_of_injOn hcode_inj, Finset.card_powerset]

private lemma dyadicLogRatio_gapSet_two_pow {m : ℕ} (hm : 0 < m) :
    dyadicLogRatio gapSet ((2 : ℝ) ^ (-(m : ℤ))) =
      (((Finset.range m).filter (fun i ↦ gapPred i = true)).card : ℝ) / (m : ℝ) := by
  have hm_real : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hinv : (1 : ℝ) / (2 : ℝ) ^ (-(m : ℤ)) = (2 : ℝ) ^ m := by
    rw [one_div, ← zpow_neg, neg_neg, zpow_natCast]
  rw [dyadicLogRatio_def, dyadicCoverNumber_gapSet_two_pow m, hinv, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow, Real.log_pow]
  field_simp [hm_real, hlog2]

/-- Scale-sequence dependence of `nonstdMinkowskiDim`: there exist a bounded nonempty subset
`A ⊆ EuclideanSpace ℝ (Fin 1)` and two positive sequences `ε₁ ε₂ : ℕ → ℝ` tending to `0` such that
`nonstdMinkowskiDim Q ε₁ A = 0` and `nonstdMinkowskiDim Q ε₂ A = 1` for every free ultrafilter `Q`
on `ℕ`. -/
theorem nonstdMinkowskiDim_sequence_dependence :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 1))) (ε₁ ε₂ : ℕ → ℝ),
      Bornology.IsBounded A ∧ A.Nonempty ∧
      (∀ n, 0 < ε₁ n) ∧ Filter.Tendsto ε₁ Filter.atTop (𝓝 0) ∧
      (∀ n, 0 < ε₂ n) ∧ Filter.Tendsto ε₂ Filter.atTop (𝓝 0) ∧
      ∀ Q : Ultrafilter ℕ, Q.IsFree →
        nonstdMinkowskiDim Q ε₁ A = 0 ∧ nonstdMinkowskiDim Q ε₂ A = 1 := by
  let m₁ : ℕ → ℕ := fun n ↦ 2 ^ ((2 * n + 1) ^ 2)
  let m₂ : ℕ → ℕ := fun n ↦ 2 ^ ((2 * n + 2) ^ 2)
  let ε₁ : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-(m₁ n : ℤ))
  let ε₂ : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-(m₂ n : ℤ))
  have hhalf_pow : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hm₁_ge : ∀ n : ℕ, n ≤ m₁ n := fun n ↦ by
    dsimp [m₁]
    have h1 : n ≤ (2 * n + 1) ^ 2 := by nlinarith
    exact h1.trans (Nat.le_of_lt (Nat.lt_pow_self one_lt_two))
  have hm₂_ge : ∀ n : ℕ, n ≤ m₂ n := fun n ↦ by
    dsimp [m₂]
    have h1 : n ≤ (2 * n + 2) ^ 2 := by nlinarith
    exact h1.trans (Nat.le_of_lt (Nat.lt_pow_self one_lt_two))
  have hε₁_eq : ε₁ = fun n ↦ (1 / 2 : ℝ) ^ m₁ n := by
    ext n; dsimp [ε₁]; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have hε₂_eq : ε₂ = fun n ↦ (1 / 2 : ℝ) ^ m₂ n := by
    ext n; dsimp [ε₂]; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have hε₁_zero : Filter.Tendsto ε₁ Filter.atTop (𝓝 0) := by
    rw [hε₁_eq]
    exact hhalf_pow.comp (tendsto_atTop_mono hm₁_ge tendsto_id)
  have hε₂_zero : Filter.Tendsto ε₂ Filter.atTop (𝓝 0) := by
    rw [hε₂_eq]
    exact hhalf_pow.comp (tendsto_atTop_mono hm₂_ge tendsto_id)
  have hlim₁ : Filter.Tendsto (fun n ↦ dyadicLogRatio gapSet (ε₁ n)) Filter.atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_)
      (hhalf_pow.comp (tendsto_atTop_mono (fun n : ℕ ↦ (by omega : n ≤ 4 * n + 1)) tendsto_id))
    · rw [dyadicLogRatio_gapSet_two_pow (by dsimp [m₁]; positivity)]
      positivity
    · rw [dyadicLogRatio_gapSet_two_pow (by dsimp [m₁]; positivity)]
      have hsub : (Finset.range (m₁ n)).filter (fun i ↦ gapPred i = true) ⊆
          Finset.range (2 ^ ((2 * n) ^ 2)) := by
        intro i hi
        rw [Finset.mem_filter, Finset.mem_range] at hi
        rw [Finset.mem_range]
        by_contra hge
        have hlo : 2 ^ ((2 * n + 1 - 1) ^ 2) ≤ i := by simpa using not_lt.mp hge
        have hsq := sqrt_log_eq_pred_of_mem_block (s := 2 * n + 1) (by omega) hlo hi.1
        have hpred : gapPred i = false := by
          simp [gapPred, hsq]
        rw [hi.2] at hpred
        exact Bool.false_ne_true hpred.symm
      have hcard_le : ((Finset.range (m₁ n)).filter (fun i ↦ gapPred i = true)).card ≤
          2 ^ ((2 * n) ^ 2) :=
        (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
      have hm₁_factor : (m₁ n : ℝ) = (2 : ℝ) ^ ((2 * n) ^ 2) * (2 : ℝ) ^ (4 * n + 1) := by
        dsimp [m₁]
        have hexp : (2 * n + 1) ^ 2 = (2 * n) ^ 2 + (4 * n + 1) := by ring
        rw [hexp, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      calc (((Finset.range (m₁ n)).filter (fun i ↦ gapPred i = true)).card : ℝ) / (m₁ n : ℝ)
        _ ≤ ((2 ^ ((2 * n) ^ 2) : ℕ) : ℝ) / (m₁ n : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (Nat.cast_nonneg _)
        _ = (1 / 2 : ℝ) ^ (4 * n + 1) := by
          rw [hm₁_factor, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
          have hpos : (2 : ℝ) ^ ((2 * n) ^ 2) ≠ 0 := by positivity
          field_simp [hpos]
  have hlim₂ : Filter.Tendsto (fun n ↦ dyadicLogRatio gapSet (ε₂ n)) Filter.atTop (𝓝 1) := by
    have hlow_tend : Filter.Tendsto (fun n : ℕ ↦ 1 - (1 / 2 : ℝ) ^ (4 * n + 3))
        Filter.atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (hhalf_pow.comp (tendsto_atTop_mono (fun n : ℕ ↦ (by omega : n ≤ 4 * n + 3)) tendsto_id))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_tend tendsto_const_nhds
      (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [dyadicLogRatio_gapSet_two_pow (by dsimp [m₂]; positivity)]
      have hIco_sub : Finset.Ico (m₁ n) (m₂ n) ⊆
          (Finset.range (m₂ n)).filter (fun i ↦ gapPred i = true) := by
        intro i hi
        rw [Finset.mem_Ico] at hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi.2, ?_⟩
        have hlo : 2 ^ ((2 * n + 2 - 1) ^ 2) ≤ i := hi.1
        have hsq := sqrt_log_eq_pred_of_mem_block (s := 2 * n + 2) (by omega) hlo hi.2
        simp [gapPred, hsq]
      have hm₁_le_m₂ : m₁ n ≤ m₂ n :=
        Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (by omega) 2)
      have hcard_ge : m₂ n - m₁ n ≤
          ((Finset.range (m₂ n)).filter (fun i ↦ gapPred i = true)).card := by
        calc m₂ n - m₁ n
          _ = (Finset.Ico (m₁ n) (m₂ n)).card := (Nat.card_Ico _ _).symm
          _ ≤ ((Finset.range (m₂ n)).filter (fun i ↦ gapPred i = true)).card :=
            Finset.card_le_card hIco_sub
      have hm₂_factor : (m₂ n : ℝ) = (m₁ n : ℝ) * (2 : ℝ) ^ (4 * n + 3) := by
        dsimp [m₁, m₂]
        have hexp : (2 * n + 2) ^ 2 = (2 * n + 1) ^ 2 + (4 * n + 3) := by ring
        rw [hexp, pow_add]
        push_cast
        rfl
      have hm₁_pos : (0 : ℝ) < (m₁ n : ℝ) := by dsimp [m₁]; positivity
      have hm₂_pos : (0 : ℝ) < (m₂ n : ℝ) := by dsimp [m₂]; positivity
      calc 1 - (1 / 2 : ℝ) ^ (4 * n + 3)
        _ = ((m₂ n : ℝ) - (m₁ n : ℝ)) / (m₂ n : ℝ) := by
          rw [sub_div, div_self hm₂_pos.ne', hm₂_factor, one_div, inv_pow]
          have hp : (2 : ℝ) ^ (4 * n + 3) ≠ 0 := by positivity
          field_simp [hm₁_pos.ne', hp]
        _ = ((m₂ n - m₁ n : ℕ) : ℝ) / (m₂ n : ℝ) := by
          rw [Nat.cast_sub hm₁_le_m₂]
        _ ≤ (((Finset.range (m₂ n)).filter (fun i ↦ gapPred i = true)).card : ℝ) / (m₂ n : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard_ge) hm₂_pos.le
    · rw [dyadicLogRatio_gapSet_two_pow (by dsimp [m₂]; positivity)]
      have hle : ((Finset.range (m₂ n)).filter (fun i ↦ gapPred i = true)).card ≤ m₂ n :=
        (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
      exact div_le_one_of_le₀ (by exact_mod_cast hle) (Nat.cast_nonneg _)
  refine ⟨gapSet, ε₁, ε₂, isBounded_gapSet, nonempty_gapSet,
    fun n ↦ by positivity, hε₁_zero, fun n ↦ by positivity, hε₂_zero, fun Q hQ ↦ ?_⟩
  rw [nonstdMinkowskiDim_def, nonstdMinkowskiDim_def, nonstdFunLimit_def,
    nonstdFunLimit_def]
  exact ⟨hQ.limUnder_eq_of_tendsto_atTop hlim₁, hQ.limUnder_eq_of_tendsto_atTop hlim₂⟩

end NonInvarianceCounterexamples

end Papers.arxiv_2102_13050

end
