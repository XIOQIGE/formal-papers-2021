module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Reza Rastegar, "Pattern
   occurrences in k-ary words revisited: A few new and old observations", arXiv:2102.00443,
   https://arxiv.org/abs/2102.00443, DOI: https://doi.org/10.1016/j.jcta.2022.105596. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00443.MarkovChain

import Papers.arxiv_2102_00443.OccurrenceSubword

/-!
# Exponential Growth Rates for Pattern Occurrences (Theorem 1.1(b))

Formalizes Theorem 1.1(b) (`\label{BM_theorem}`, line 186 and Section 3, lines 516--552) of
`main.tex` (`arXiv:2102.00443`) under standard Lean axioms,
including the unconditional `r = 0` and `d = 1` limits, the suffix-padding lower bound, the sharp
repaired `iff` characterization for arbitrary `r : ℕ`, and unconditional convergence whenever `v`
contains a simple letter (including all permutation patterns).

## Main declarations

- `tendsto_card_exactOccWords_zero_rpow`,
  `exactOccWords_eq_empty_of_toFinset_card_eq_one`,
  `tendsto_card_exactOccWords_rpow_of_toFinset_card_eq_one`,
  `card_exactOccWords_ge_pow_of_exists`, `tendsto_card_exactOccWords_rpow_iff`,
  `tendsto_card_exactOccWords_rpow_iff_general`, `exists_exactOccWords_of_count_eq_one`,
  `tendsto_card_exactOccWords_rpow_of_count_eq_one`, `tendsto_card_exactOccWords_rpow_of_nodup`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2102.00443`) Theorem 1.1(b)
(`\label{BM_theorem}`, line 186) and Section 3 (lines 516--552).

## Formalization notes

See `Papers/arxiv-2102.00443/README.md` (`## Formalization Notes`, Section 1): Theorem 1.1(b)
fails when `r` is not achieved by any word over `[k]`; repaired as an exact `iff`
(`tendsto_card_exactOccWords_rpow_iff`) and proved unconditionally when `v` has a simple letter
(`tendsto_card_exactOccWords_rpow_of_count_eq_one`).
-/

@[expose] public section

namespace Papers.arxiv_2102_00443

open List

section GrowthRateHelpers

variable {α : Type*} [LinearOrder α]

private lemma one_le_toFinset_card_of_ne_nil {v : List α} (hv : v ≠ []) :
    1 ≤ v.toFinset.card :=
  Finset.card_pos.mpr ⟨v[0]'(List.length_pos_of_ne_nil hv),
    List.mem_toFinset.mpr (List.getElem_mem _)⟩


end GrowthRateHelpers

section GrowthRates

variable {α : Type*} [LinearOrder α]

private lemma choose_le_pow_nat (n i : ℕ) : n.choose i ≤ n ^ i :=
  calc
    n.choose i ≤ i.factorial * n.choose i := Nat.le_mul_of_pos_left _ (Nat.factorial_pos i)
    _ = n.descFactorial i := (Nat.descFactorial_eq_factorial_mul_choose n i).symm
    _ ≤ n ^ i := Nat.descFactorial_le_pow n i

private lemma tendsto_const_mul_pow_mul_rpow_inv {D C : ℝ} (hD : 0 < D) (hC : 0 < C) (h : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (D ^ n * (C * (n : ℝ) ^ h)) ^ ((n : ℝ)⁻¹))
      Filter.atTop (nhds D) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hC_lim : Filter.Tendsto (fun n : ℕ ↦ C ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds (1 : ℝ)) := by
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow hC.ne').tendsto.comp hinv
  have hn_lim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds (1 : ℝ)) := by
    simpa only [Function.comp_def, one_div] using tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
  have hprod : Filter.Tendsto
      (fun n : ℕ ↦ D * (C ^ ((n : ℝ)⁻¹) * ((n : ℝ) ^ ((n : ℝ)⁻¹)) ^ h))
      Filter.atTop (nhds D) := by
    simpa using (tendsto_const_nhds (x := D)).mul (hC_lim.mul (hn_lim.pow h))
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.mul_rpow (pow_nonneg hD.le n) (mul_nonneg hC.le (pow_nonneg hn_pos.le h)),
    Real.mul_rpow hC.le (pow_nonneg hn_pos.le h),
    ← Real.rpow_natCast D n, ← Real.rpow_mul hD.le, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one,
    ← Real.rpow_natCast (n : ℝ) h, ← Real.rpow_mul hn_pos.le, mul_comm (h : ℝ),
    Real.rpow_mul hn_pos.le, Real.rpow_natCast]

private lemma card_exactOccWords_zero_le_poly_mul_pow {v : List α} {k : ℕ}
    (hd : 2 ≤ v.toFinset.card) (hdk : v.toFinset.card ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, max (v.length * k.choose v.toFinset.card) 1 ≤ n →
      ((exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card : ℝ) ≤
        ((v.toFinset.card - 1 : ℕ) : ℝ) ^ n *
          (C * (n : ℝ) ^ (v.length * k.choose v.toFinset.card)) := by
  let h := v.length * k.choose v.toFinset.card
  let c : ℝ := ((k - v.toFinset.card + 1 : ℕ) : ℝ) / ((v.toFinset.card - 1 : ℕ) : ℝ)
  let M : ℝ := max c 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right c 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  refine ⟨((h + 1 : ℕ) : ℝ) * M ^ h, by positivity, fun n hn ↦ ?_⟩
  refine (card_exactOccWords_zero_bounds_real hd hdk (le_trans (le_max_left h 1) hn)).2.trans
    (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg _) n))
  calc
    ∑ i ∈ Finset.range (h + 1), (n.choose i : ℝ) * c ^ i
      ≤ ∑ _i ∈ Finset.range (h + 1), (n : ℝ) ^ h * M ^ h := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hih : i ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hch : (n.choose i : ℝ) ≤ (n : ℝ) ^ h := by
          exact_mod_cast (choose_le_pow_nat n i).trans
            (Nat.pow_le_pow_right (le_trans (le_max_right h 1) hn) hih)
        have hci : c ^ i ≤ M ^ h :=
          (pow_le_pow_left₀ (by positivity) (le_max_left c 1) i).trans (pow_le_pow_right₀ hM1 hih)
        exact mul_le_mul hch hci (by positivity) (by positivity)
    _ = ((h + 1 : ℕ) : ℝ) * M ^ h * (n : ℝ) ^ h := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Unconditional `r = 0` growth-rate limit: for every nonempty `v` with `v.toFinset.card ≤ k`,
`((exactOccWords v 0 Finset.univ n).card : ℝ) ^ (n : ℝ)⁻¹ → v.toFinset.card - 1`. -/
theorem tendsto_card_exactOccWords_zero_rpow {v : List α} (hv : v ≠ []) {k : ℕ}
    (hdk : v.toFinset.card ≤ k) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card : ℝ) ^ ((n : ℝ)⁻¹))
      Filter.atTop (nhds ((v.toFinset.card - 1 : ℕ) : ℝ)) := by
  have hd1_le := one_le_toFinset_card_of_ne_nil hv
  by_cases hd1 : v.toFinset.card = 1
  · rw [hd1]; simp only [Nat.sub_self, Nat.cast_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop ((v.length - 1) * k + 1)] with n hn
    have hcard := card_exactOccWords_zero_eq_zero_of_toFinset_card_eq_one hv hd1 (hd1 ▸ hdk)
      (n := n) (by omega)
    rw [hcard, Nat.cast_zero, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]
  · have hd2 : 2 ≤ v.toFinset.card := by omega
    let D : ℝ := ((v.toFinset.card - 1 : ℕ) : ℝ)
    have hD_pos : 0 < D := Nat.cast_pos.mpr (by omega)
    obtain ⟨C, hC_pos, hC_ub⟩ := card_exactOccWords_zero_le_poly_mul_pow hd2 hdk
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_mul_pow_mul_rpow_inv hD_pos hC_pos (v.length * k.choose v.toFinset.card))
      ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlb : D ^ n ≤ ((exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card : ℝ) := by
        dsimp only [D]; exact_mod_cast pow_sub_one_le_card_exactOccWords_zero hv hdk n
      calc
        D = (D ^ n) ^ ((n : ℝ)⁻¹) := by
          rw [← Real.rpow_natCast D n, ← Real.rpow_mul hD_pos.le, mul_inv_cancel₀ hn_pos.ne',
            Real.rpow_one]
        _ ≤ ((exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card : ℝ) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg hD_pos.le n) hlb (inv_nonneg.mpr hn_pos.le)
    · filter_upwards [Filter.eventually_ge_atTop (max (v.length * k.choose v.toFinset.card) 1)]
        with n hn
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (hC_ub n hn) (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- For a constant-letter pattern (`v ≠ []`, `v.toFinset.card = 1`),
`exactOccWords v r Finset.univ n` is empty for all `n > r * v.length + (v.length - 1) * k`. -/
theorem exactOccWords_eq_empty_of_toFinset_card_eq_one {v : List α} (hv : v ≠ []) {k : ℕ}
    (hd1 : v.toFinset.card = 1) (hk : 1 ≤ k) (r : ℕ) {n : ℕ}
    (hn : r * v.length + (v.length - 1) * k < n) :
    exactOccWords v r (Finset.univ : Finset (Fin k)) n = ∅ := by
  rw [← Finset.card_eq_zero]
  have hub := card_exactOccWords_le_sum_avoid hv r (Finset.univ : Finset (Fin k)) n
  have hzero : ∑ s ∈ Finset.range (min n (r * v.length) + 1),
      (Finset.univ : Finset (Fin k)).card ^ s * n.choose s *
        (exactOccWords v 0 (Finset.univ : Finset (Fin k)) (n - s)).card = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by
      have := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) (min_le_right _ _)
      rw [card_exactOccWords_zero_eq_zero_of_toFinset_card_eq_one hv hd1 hk (n := n - s)
        (by omega), mul_zero]
  rw [hzero] at hub; exact Nat.eq_zero_of_le_zero hub

/-- For a constant-letter pattern (`v ≠ []`, `v.toFinset.card = 1`) and any `1 ≤ k`, `r : ℕ`, the
`n`-th root growth rate of `exactOccWords v r Finset.univ n` equals `0` unconditionally. -/
theorem tendsto_card_exactOccWords_rpow_of_toFinset_card_eq_one {v : List α} (hv : v ≠ [])
    {k : ℕ} (hd1 : v.toFinset.card = 1) (hk : 1 ≤ k) (r : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ) ^ ((n : ℝ)⁻¹))
      Filter.atTop (nhds (0 : ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (r * v.length + (v.length - 1) * k + 1)] with n hn
  have hemp := exactOccWords_eq_empty_of_toFinset_card_eq_one hv hd1 hk r (n := n) (by omega)
  rw [hemp, Finset.card_empty, Nat.cast_zero,
    Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]

private lemma letterRank_eq_of_isOrderIsomorphic_aux {β : Type*} [LinearOrder β] {m : ℕ}
    {a : Fin m → α} {b : Fin m → β} (hiso : IsOrderIsomorphic a b) (i : Fin m) :
    ((Finset.univ.image a).filter (· < a i)).card =
      ((Finset.univ.image b).filter (· < b i)).card := by
  refine Finset.card_bij
    (fun x hx ↦ b (Classical.choose (Finset.mem_image.mp (Finset.filter_subset _ _ hx))))
    ?_ ?_ ?_
  · intro x hx
    have hs := Classical.choose_spec (Finset.mem_image.mp (Finset.filter_subset _ _ hx))
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    rw [← hiso _ i, hs.2]; exact (Finset.mem_filter.mp hx).2
  · intro x₁ hx₁ x₂ hx₂ heq
    have h₁ := Classical.choose_spec (Finset.mem_image.mp (Finset.filter_subset _ _ hx₁))
    have h₂ := Classical.choose_spec (Finset.mem_image.mp (Finset.filter_subset _ _ hx₂))
    exact h₁.2.symm.trans (((isOrderIsomorphic_eq_iff hiso _ _).mpr heq).trans h₂.2)
  · intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.filter_subset _ _ hy)
    have hm : a j ∈ (Finset.univ.image a).filter (· < a i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (hiso j i).mpr (Finset.mem_filter.mp hy).2⟩
    exact ⟨a j, hm, (isOrderIsomorphic_eq_iff hiso _ j).mp
      (Classical.choose_spec (Finset.mem_image.mp (Finset.filter_subset _ _ hm))).2⟩

private lemma ofFn_get_mem_patternInstances {v : List α} {k : ℕ} {w : List (Fin k)}
    (f : PatternOccEmbedding v w) :
    (List.ofFn fun i : Fin v.length ↦ w.get (f i)) ∈ patternInstances v k := by
  rw [mem_patternInstances_iff_isOrderIsomorphic]
  refine ⟨List.length_ofFn, fun p q ↦ ?_⟩
  change (List.ofFn fun i ↦ w.get (f i)).get (p.cast List.length_ofFn.symm) <
      (List.ofFn fun i ↦ w.get (f i)).get (q.cast List.length_ofFn.symm) ↔ v.get p < v.get q
  simp only [List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast]
  exact f.get_apply_lt_iff p q

private lemma card_split_lt_gt {γ : Type*} [LinearOrder γ] {S : Finset γ} {a : γ} (ha : a ∈ S) :
    (S.filter (· < a)).card + 1 + (S.filter (a < ·)).card = S.card := by
  have hpart : S = insert a (S.filter (· < a) ∪ S.filter (a < ·)) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hx ↦ ?_, fun h ↦ by rcases h with (rfl | ⟨hx, _⟩ | ⟨hx, _⟩) <;> assumption⟩
    rcases lt_trichotomy x a with hlt | rfl | hgt
    · exact Or.inr (Or.inl ⟨hx, hlt⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨hx, hgt⟩)
  have hdisj : _root_.Disjoint (S.filter (· < a)) (S.filter (a < ·)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hc := congrArg Finset.card hpart
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_union_of_disjoint hdisj] at hc; omega

/-- Suffix-padding lower bound: if there exists a length-`n₀` word over `Fin k` with `r`
occurrences of nonempty `v` (`v.toFinset.card ≤ k`), then for every `n ≥ n₀`, at least
`(v.toFinset.card - 1) ^ (n - n₀)` length-`n` words over `Fin k` have `r` occurrences of `v`. -/
theorem card_exactOccWords_ge_pow_of_exists {v : List α} (hv : v ≠ []) {k : ℕ}
    (hdk : v.toFinset.card ≤ k) {r n₀ : ℕ}
    (hex : 0 < (exactOccWords v r (Finset.univ : Finset (Fin k)) n₀).card) {n : ℕ} (hn : n₀ ≤ n) :
    (v.toFinset.card - 1) ^ (n - n₀) ≤
      (exactOccWords v r (Finset.univ : Finset (Fin k)) n).card := by
  have hvpos : 0 < v.length := List.length_pos_of_ne_nil hv
  have hd : 1 ≤ v.toFinset.card := one_le_toFinset_card_of_ne_nil hv
  let d := v.toFinset.card
  let lastIdx : Fin v.length := ⟨v.length - 1, by omega⟩
  let r_last : ℕ := (v.toFinset.filter (· < v.get lastIdx)).card
  have hr_lt : r_last < d := by
    have := card_split_lt_gt (List.mem_toFinset.mpr (List.get_mem v lastIdx)); omega
  let B₁ : Finset (Fin k) := Finset.univ.filter fun a : Fin k ↦ a.val < r_last
  let B₂ : Finset (Fin k) := Finset.univ.filter fun a : Fin k ↦ k - (d - 1 - r_last) ≤ a.val
  let B : Finset (Fin k) := B₁ ∪ B₂
  have hB₁_card : B₁.card = r_last := by
    rw [show B₁ = Finset.Iio ⟨r_last, by omega⟩ by ext x; simp [B₁, Fin.lt_def], Fin.card_Iio]
  have hB₂_card : B₂.card = d - 1 - r_last := by
    by_cases h0 : d - 1 - r_last = 0
    · rw [show B₂ = ∅ by ext x; simp [B₂]; omega, Finset.card_empty, h0]
    · rw [show B₂ = Finset.Ici ⟨k - (d - 1 - r_last), by omega⟩ by ext x; simp [B₂, Fin.le_def],
        Fin.card_Ici]; dsimp only; omega
  have hB_card : B.card = d - 1 := by
    have hdisj : _root_.Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [Finset.card_union_of_disjoint hdisj, hB₁_card, hB₂_card]; omega
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hex
  obtain ⟨hw₀_on, hw₀_occ⟩ := mem_exactOccWords.mp hw₀
  have hw₀_len : w₀.length = n₀ := (mem_wordsOn.mp hw₀_on).1
  have hocc_append : ∀ u ∈ wordsOn B (n - n₀), patternOccCount v (w₀ ++ u) = r := by
    intro u hu
    have hbound : ∀ (f : PatternOccEmbedding v (w₀ ++ u)) (i : Fin v.length),
        (f i).val < w₀.length := by
      intro f i
      have hle_last : (f i).val ≤ (f lastIdx).val := by
        rcases eq_or_lt_of_le (show i ≤ lastIdx from Nat.le_sub_one_of_lt i.isLt) with rfl | hlt
        · exact le_rfl
        · exact (f.strictMono hlt).le
      refine lt_of_le_of_lt hle_last ?_
      by_contra hge
      have hge' : w₀.length ≤ (f lastIdx).val := not_lt.mp hge
      have hlt_app : (f lastIdx).val < w₀.length + u.length :=
        (f lastIdx).isLt.trans_eq (List.length_append ..)
      let a : Fin k := (w₀ ++ u).get (f lastIdx)
      have ha_B : a ∈ B := (mem_wordsOn.mp hu).2 a <| by
        have : a = u[(f lastIdx).val - w₀.length]'(by omega) := by
          simp only [a, List.get_eq_getElem]; exact List.getElem_append_right hge'
        rw [this]; exact List.getElem_mem _
      let U : Finset (Fin k) := Finset.univ.image fun j : Fin v.length ↦ (w₀ ++ u).get (f j)
      have hr_U : (U.filter (· < a)).card = r_last := by
        have h := letterRank_eq_of_isOrderIsomorphic_aux f.orderIso_values lastIdx
        rwa [show Finset.univ.image v.get = v.toFinset by
          ext x; simp [List.mem_toFinset, List.mem_iff_get]] at h
      have hU_card : U.card = d := by
        have hset : (List.ofFn fun j : Fin v.length ↦ (w₀ ++ u).get (f j)).toFinset = U := by
          ext x; simp [U, List.mem_toFinset, List.mem_ofFn]
        rw [← hset]; exact card_toFinset_of_mem_patternInstances (ofFn_get_mem_patternInstances f)
      have hsplit : (U.filter (· < a)).card + 1 + (U.filter (a < ·)).card = U.card :=
        card_split_lt_gt (Finset.mem_image_of_mem _ (Finset.mem_univ lastIdx) : a ∈ U)
      have hlt_le : (U.filter (· < a)).card ≤ a.val := by
        simpa [Fin.card_Iio] using Finset.card_le_card (s := U.filter (· < a)) (t := Finset.Iio a)
          fun _ hx ↦ Finset.mem_Iio.mpr (Finset.mem_filter.mp hx).2
      have hgt_le : (U.filter (a < ·)).card ≤ k - 1 - a.val := by
        simpa [Fin.card_Ioi] using Finset.card_le_card (s := U.filter (a < ·)) (t := Finset.Ioi a)
          fun _ hx ↦ Finset.mem_Ioi.mpr (Finset.mem_filter.mp hx).2
      rcases Finset.mem_union.mp ha_B with ha1 | ha2
      · have := (Finset.mem_filter.mp ha1).2; omega
      · have := (Finset.mem_filter.mp ha2).2; omega
    let emb : PatternOccEmbedding v w₀ ≃ PatternOccEmbedding v (w₀ ++ u) :=
      { toFun := fun g ↦
          { toOrderEmbedding := g.toOrderEmbedding.trans
              (Fin.castLEOrderEmb (by simp : w₀.length ≤ (w₀ ++ u).length))
            orderIso_values := fun i j ↦ by
              change (w₀ ++ u).get ⟨(g i).val, _⟩ < (w₀ ++ u).get ⟨(g j).val, _⟩ ↔
                v.get i < v.get j
              simp only [List.get_eq_getElem, List.getElem_append_left (g i).isLt,
                List.getElem_append_left (g j).isLt]
              exact g.get_apply_lt_iff i j }
        invFun := fun f ↦
          { toOrderEmbedding := OrderEmbedding.ofStrictMono (fun i ↦ ⟨(f i).val, hbound f i⟩)
              (fun _ _ hij ↦ Fin.lt_def.mpr (f.strictMono hij))
            orderIso_values := fun i j ↦ by
              change w₀.get ⟨(f i).val, hbound f i⟩ < w₀.get ⟨(f j).val, hbound f j⟩ ↔
                v.get i < v.get j
              rw [List.get_eq_getElem, List.get_eq_getElem,
                ← List.getElem_append_left (bs := u) (hbound f i),
                ← List.getElem_append_left (bs := u) (hbound f j)]
              exact f.get_apply_lt_iff i j }
        left_inv := fun _ ↦ PatternOccEmbedding.ext fun _ ↦ Fin.ext rfl
        right_inv := fun _ ↦ PatternOccEmbedding.ext fun _ ↦ Fin.ext rfl }
    rw [patternOccCount_eq_card_fintype, ← Fintype.card_congr emb,
      ← patternOccCount_eq_card_fintype, hw₀_occ]
  have himg_sub : (wordsOn B (n - n₀)).image (w₀ ++ ·) ⊆
      exactOccWords v r (Finset.univ : Finset (Fin k)) n := by
    intro w hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    rw [mem_exactOccWords, mem_wordsOn]
    exact ⟨⟨by rw [List.length_append, hw₀_len, (mem_wordsOn.mp hu).1]; omega,
      fun _ _ ↦ Finset.mem_univ _⟩, hocc_append u hu⟩
  calc
    (v.toFinset.card - 1) ^ (n - n₀) = B.card ^ (n - n₀) := by rw [hB_card]
    _ = (wordsOn B (n - n₀)).card := (card_wordsOn B (n - n₀)).symm
    _ = ((wordsOn B (n - n₀)).image (w₀ ++ ·)).card :=
      (Finset.card_image_of_injective _ (List.append_right_injective w₀)).symm
    _ ≤ (exactOccWords v r (Finset.univ : Finset (Fin k)) n).card := Finset.card_le_card himg_sub

/-- Sharp growth-rate characterization for `2 ≤ v.toFinset.card ≤ k`: the `n`-th root of
`(exactOccWords v r Finset.univ n).card` converges to `v.toFinset.card - 1` iff at least one word
over `Fin k` contains `v` exactly `r` times. -/
theorem tendsto_card_exactOccWords_rpow_iff {v : List α} (hv : v ≠ []) {k : ℕ}
    (hd : 2 ≤ v.toFinset.card) (hdk : v.toFinset.card ≤ k) (r : ℕ) :
    Filter.Tendsto
        (fun n : ℕ ↦
          ((exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ) ^ ((n : ℝ)⁻¹))
        Filter.atTop (nhds ((v.toFinset.card - 1 : ℕ) : ℝ)) ↔
      ∃ n₀ : ℕ, 0 < (exactOccWords v r (Finset.univ : Finset (Fin k)) n₀).card := by
  let D : ℝ := ((v.toFinset.card - 1 : ℕ) : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (by omega)
  constructor
  · intro htend; by_contra hnone; push Not at hnone
    have hzero : Filter.Tendsto
        (fun n : ℕ ↦
          ((exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ) ^ ((n : ℝ)⁻¹))
        Filter.atTop (nhds (0 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [Nat.eq_zero_of_le_zero (hnone n), Nat.cast_zero,
        Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]
    exact hD_pos.ne' (tendsto_nhds_unique htend hzero)
  · rintro ⟨n₀, hex⟩
    let h := v.length * k.choose v.toFinset.card
    let s_max := r * v.length
    obtain ⟨C, hC_pos, hC_ub⟩ := card_exactOccWords_zero_le_poly_mul_pow hd hdk
    have hD_ge1 : (1 : ℝ) ≤ D := by
      dsimp only [D]; exact_mod_cast (show 1 ≤ v.toFinset.card - 1 by omega)
    have hk1 : 1 ≤ k := by omega
    let C' : ℝ := ((s_max + 1 : ℕ) : ℝ) * (k : ℝ) ^ s_max * C
    have hC'_pos : 0 < C' := by positivity
    have hlb_lim : Filter.Tendsto (fun n : ℕ ↦ (D ^ n * (D ^ n₀)⁻¹) ^ ((n : ℝ)⁻¹))
        Filter.atTop (nhds D) := by
      simpa using tendsto_const_mul_pow_mul_rpow_inv hD_pos (inv_pos.mpr (pow_pos hD_pos n₀)) 0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_lim
      (tendsto_const_mul_pow_mul_rpow_inv hD_pos hC'_pos (s_max + h)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (max n₀ 1)] with n hn
      have hn0 : n₀ ≤ n := le_trans (le_max_left n₀ 1) hn
      have hge : D ^ (n - n₀) ≤
          ((exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ) := by
        dsimp only [D]; exact_mod_cast card_exactOccWords_ge_pow_of_exists hv hdk hex hn0
      have hpow_eq : D ^ n * (D ^ n₀)⁻¹ = D ^ (n - n₀) := by
        calc
          D ^ n * (D ^ n₀)⁻¹ = D ^ (n - n₀ + n₀) * (D ^ n₀)⁻¹ := by rw [Nat.sub_add_cancel hn0]
          _ = D ^ (n - n₀) := by rw [pow_add, mul_inv_cancel_right₀ (pow_ne_zero n₀ hD_pos.ne')]
      rw [hpow_eq]
      exact Real.rpow_le_rpow (pow_nonneg hD_pos.le _) hge (inv_nonneg.mpr (Nat.cast_nonneg n))
    · filter_upwards [Filter.eventually_ge_atTop (s_max + max h 1)] with n hn
      have hn1 : 1 ≤ n := by omega
      have h1 : ((exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ) ≤
          ∑ s ∈ Finset.range (s_max + 1), (k : ℝ) ^ s * (n.choose s : ℝ) *
            ((exactOccWords v 0 (Finset.univ : Finset (Fin k)) (n - s)).card : ℝ) := by
        have hub := card_exactOccWords_le_sum_avoid hv r (Finset.univ : Finset (Fin k)) n
        rw [min_eq_right (show s_max ≤ n by omega)] at hub
        have hcast : ((exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ) ≤
            ((∑ s ∈ Finset.range (s_max + 1), (Finset.univ : Finset (Fin k)).card ^ s *
              n.choose s * (exactOccWords v 0 (Finset.univ : Finset (Fin k)) (n - s)).card : ℕ) :
              ℝ) := Nat.cast_le.mpr hub
        simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_sum, Nat.cast_mul,
          Nat.cast_pow] using hcast
      have hub_real : ((exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ) ≤
          D ^ n * (C' * (n : ℝ) ^ (s_max + h)) := by
        refine h1.trans ?_
        calc
          ∑ s ∈ Finset.range (s_max + 1), (k : ℝ) ^ s * (n.choose s : ℝ) *
              ((exactOccWords v 0 (Finset.univ : Finset (Fin k)) (n - s)).card : ℝ)
            ≤ ∑ _s ∈ Finset.range (s_max + 1),
                (k : ℝ) ^ s_max * (n : ℝ) ^ s_max * (D ^ n * (C * (n : ℝ) ^ h)) := by
              refine Finset.sum_le_sum fun s hs ↦ ?_
              have hsle : s ≤ s_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
              have hk_le : (k : ℝ) ^ s ≤ (k : ℝ) ^ s_max :=
                pow_le_pow_right₀ (by exact_mod_cast hk1) hsle
              have hch_le : (n.choose s : ℝ) ≤ (n : ℝ) ^ s_max := by
                exact_mod_cast (choose_le_pow_nat n s).trans (Nat.pow_le_pow_right hn1 hsle)
              have hav_le : ((exactOccWords v 0 (Finset.univ : Finset (Fin k)) (n - s)).card : ℝ) ≤
                  D ^ n * (C * (n : ℝ) ^ h) :=
                (hC_ub (n - s) (by omega)).trans <|
                  mul_le_mul (pow_le_pow_right₀ hD_ge1 (Nat.sub_le n s))
                    (mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (Nat.cast_nonneg _)
                        (Nat.cast_le.mpr (Nat.sub_le n s)) h)
                      hC_pos.le) (by positivity) (by positivity)
              exact mul_le_mul (mul_le_mul hk_le hch_le (by positivity) (by positivity))
                hav_le (by positivity) (by positivity)
          _ = D ^ n * (C' * (n : ℝ) ^ (s_max + h)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_add]
              dsimp only [C']; ring
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hub_real (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- General growth-rate characterization for every nonempty `v` with `v.toFinset.card ≤ k`: the
`n`-th root converges to `v.toFinset.card - 1` iff either `v.toFinset.card = 1` or at least one
word over `Fin k` contains `v` exactly `r` times. -/
theorem tendsto_card_exactOccWords_rpow_iff_general {v : List α} (hv : v ≠ []) {k : ℕ}
    (hdk : v.toFinset.card ≤ k) (r : ℕ) :
    Filter.Tendsto
        (fun n : ℕ ↦
          ((exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ) ^ ((n : ℝ)⁻¹))
        Filter.atTop (nhds ((v.toFinset.card - 1 : ℕ) : ℝ)) ↔
      v.toFinset.card = 1 ∨
        ∃ n₀ : ℕ, 0 < (exactOccWords v r (Finset.univ : Finset (Fin k)) n₀).card := by
  have hd1_le := one_le_toFinset_card_of_ne_nil hv
  by_cases hd1 : v.toFinset.card = 1
  · refine ⟨fun _ ↦ Or.inl hd1, fun _ ↦ ?_⟩
    rw [hd1]; simpa only [Nat.sub_self, Nat.cast_zero] using
      tendsto_card_exactOccWords_rpow_of_toFinset_card_eq_one hv hd1 (hd1 ▸ hdk) r
  · rw [or_iff_right hd1]
    exact tendsto_card_exactOccWords_rpow_iff hv (by omega) hdk r

private lemma strictMono_nat_eq_id {m : ℕ} {g : ℕ → ℕ}
    (hsm : ∀ i j, i < m → j < m → i < j → g i < g j)
    (hlt : ∀ i, i < m → g i < m) : ∀ i, i < m → g i = i := by
  have hge : ∀ i, i < m → i ≤ g i := fun i ↦ by
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro hi; have := ih (by omega); have := hsm i (i + 1) (by omega) hi (by omega); omega
  have hle : ∀ t i, i < m → m - 1 - i = t → g i ≤ i := fun t ↦ by
    induction t with
    | zero => intro i hi _; have := hlt i hi; omega
    | succ t ih =>
      intro i hi _; have := ih (i + 1) (by omega) (by omega)
      have := hsm i (i + 1) hi (by omega) (by omega); omega
  intro i hi; exact le_antisymm (hle (m - 1 - i) i hi rfl) (hge i hi)

private lemma rank_lt_of_lt {γ : Type*} [LinearOrder γ] {S : Finset γ} {x y : γ}
    (hx : x ∈ S) (hxy : x < y) : (S.filter (· < x)).card < (S.filter (· < y)).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans hxy⟩,
    fun heq ↦ ?_⟩)
  have hmem : x ∈ S.filter (· < y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
  rw [← heq] at hmem; exact lt_irrefl x (Finset.mem_filter.mp hmem).2

private lemma patternInstances_eq_of_toFinset_eq {v : List α} {k : ℕ} {w₁ w₂ : List (Fin k)}
    (hw₁ : w₁ ∈ patternInstances v k) (hw₂ : w₂ ∈ patternInstances v k)
    (hset : w₁.toFinset = w₂.toFinset) : w₁ = w₂ := by
  obtain ⟨h₁, hiso₁⟩ := mem_patternInstances_iff_isOrderIsomorphic.mp hw₁
  obtain ⟨h₂, hiso₂⟩ := mem_patternInstances_iff_isOrderIsomorphic.mp hw₂
  refine List.ext_getElem (h₁.trans h₂.symm) fun j hj₁ _ ↦ ?_
  let i : Fin v.length := ⟨j, h₁ ▸ hj₁⟩
  have himg : ∀ {w : List (Fin k)} (h : w.length = v.length),
      Finset.univ.image (fun t : Fin v.length ↦ w.get (t.cast h.symm)) = w.toFinset := fun h ↦ by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_iff_get]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t.cast h.symm, ht⟩, fun ⟨t, ht⟩ ↦ ⟨t.cast h, by simpa using ht⟩⟩
  have hr₁ := letterRank_eq_of_isOrderIsomorphic_aux hiso₁ i
  have hr₂ := letterRank_eq_of_isOrderIsomorphic_aux hiso₂ i
  rw [himg h₁] at hr₁; rw [himg h₂, ← hset] at hr₂
  have hrank := hr₁.trans hr₂.symm
  have hm₁ : w₁.get (i.cast h₁.symm) ∈ w₁.toFinset := List.mem_toFinset.mpr (List.get_mem _ _)
  have hm₂ : w₂.get (i.cast h₂.symm) ∈ w₁.toFinset :=
    hset ▸ List.mem_toFinset.mpr (List.get_mem _ _)
  rcases lt_trichotomy (w₁.get (i.cast h₁.symm)) (w₂.get (i.cast h₂.symm)) with hlt | heq | hgt
  · exact absurd hrank (Nat.ne_of_lt (rank_lt_of_lt hm₁ hlt))
  · simpa [List.get_eq_getElem, i] using heq
  · exact absurd hrank.symm (Nat.ne_of_lt (rank_lt_of_lt hm₂ hgt))

/-- If `v` contains a letter `c` of multiplicity `1` and `v.toFinset.card ≤ k`, then every
occurrence count `r : ℕ` is achieved by at least one word over `Fin k`. -/
theorem exists_exactOccWords_of_count_eq_one {v : List α} (hc : ∃ c ∈ v, v.count c = 1)
    {k : ℕ} (hdk : v.toFinset.card ≤ k) (r : ℕ) :
    ∃ n₀ : ℕ, 0 < (exactOccWords v r (Finset.univ : Finset (Fin k)) n₀).card := by
  obtain ⟨c, hc_mem, hc_cnt⟩ := hc
  have hv : v ≠ [] := List.ne_nil_of_mem hc_mem
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨0, Finset.card_pos.mpr ⟨[], mem_exactOccWords.mpr ⟨mem_wordsOn.mpr
      ⟨rfl, fun _ hx ↦ by cases hx⟩,
      patternOccCount_eq_zero_of_length_lt (List.length_pos_of_ne_nil hv)⟩⟩⟩
  · obtain ⟨vL, vR, hv_eq⟩ := List.append_of_mem hc_mem
    have hcnt : vL.count c + (vR.count c + 1) = 1 := by
      simpa [hv_eq, List.count_append, List.count_cons] using hc_cnt
    have hc_notL : c ∉ vL := List.count_eq_zero.mp (by omega)
    have hc_notR : c ∉ vR := List.count_eq_zero.mp (by omega)
    let p_nat : ℕ := vL.length
    have hv_len : v.length = p_nat + (vR.length + 1) := by rw [hv_eq]; simp [p_nat]
    let p : Fin v.length := ⟨p_nat, by omega⟩
    have hv_p : v.get p = c := by simp [List.get_eq_getElem, hv_eq, p, p_nat]
    have hv_uniq : ∀ i : Fin v.length, v.get i = c ↔ i = p := fun i ↦ by
      refine ⟨fun hi ↦ Fin.ext ?_, fun hi ↦ hi ▸ hv_p⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt' : i.val < vL.length := hlt
        have hmem : v.get i ∈ vL := by
          rw [List.get_eq_getElem, show v[i.val] = vL[i.val]'hlt' by
            simp [hv_eq, List.getElem_append_left hlt']]
          exact List.getElem_mem hlt'
        exact hc_notL (hi ▸ hmem)
      · have hlenR : i.val - (p_nat + 1) < vR.length := by
          have := i.isLt; dsimp only [p] at hgt; omega
        have hmem : v.get i ∈ vR := by
          rw [List.get_eq_getElem, show v[i.val] = vR[i.val - (p_nat + 1)]'hlenR by
            have hgeL : vL.length ≤ i.val := by dsimp only [p] at hgt; omega
            have hsub : i.val - vL.length = (i.val - (p_nat + 1)) + 1 := by
              dsimp only [p] at hgt; omega
            simp only [hv_eq, List.getElem_append_right hgeL, hsub, List.getElem_cons_succ]]
          exact List.getElem_mem hlenR
        exact hc_notR (hi ▸ hmem)
    let T : Finset (Fin k) := Finset.univ.image fun i : Fin v.toFinset.card ↦ Fin.castLE hdk i
    have hT_card : T.card = v.toFinset.card := by
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective hdk), Finset.card_univ,
        Fintype.card_fin]
    obtain ⟨u, hu_mem, hu_set⟩ := exists_mem_patternInstances_toFinset_eq v hT_card
    obtain ⟨hu_len, hiso⟩ := mem_patternInstances_iff_isOrderIsomorphic.mp hu_mem
    let c' : Fin k := u.get (p.cast hu_len.symm)
    have hu_uniq : ∀ i : Fin v.length, u.get (i.cast hu_len.symm) = c' ↔ i = p := fun i ↦
      (isOrderIsomorphic_eq_iff hiso i p).trans (by rw [hv_p]; exact hv_uniq i)
    let uL : List (Fin k) := u.take p_nat
    let uR : List (Fin k) := u.drop (p_nat + 1)
    have huL_len : uL.length = p_nat := by simp [uL, hu_len]; omega
    have huR_len : uR.length = v.length - (p_nat + 1) := by simp [uR, hu_len]
    let w₀ : List (Fin k) := uL ++ List.replicate r c' ++ uR
    have hw₀_len : w₀.length = v.length - 1 + r := by simp [w₀, huL_len, huR_len]; omega
    have hw₀_lt : ∀ {j : ℕ} (hj : j < p_nat), w₀[j]'(by omega) = u[j]'(by omega) := fun hj ↦ by
      dsimp only [w₀]
      rw [List.getElem_append_left (by simp [huL_len]; omega),
        List.getElem_append_left (by omega)]
      simp [uL]
    have hw₀_mid : ∀ {j : ℕ} (h1 : p_nat ≤ j) (h2 : j < p_nat + r), w₀[j]'(by omega) = c' :=
      fun h1 h2 ↦ by
        dsimp only [w₀]; rw [List.getElem_append_left (by simp [huL_len]; omega),
          List.getElem_append_right (by omega)]; simp [List.getElem_replicate]
    have hw₀_gt : ∀ {j : ℕ} (h1 : p_nat + r ≤ j) (h2 : j < w₀.length),
        w₀[j]'h2 = u[j - r + 1]'(by omega) := fun h1 h2 ↦ by
      dsimp only [w₀]; rw [List.getElem_append_right (by simp [huL_len]; omega)]
      simp only [uR, List.getElem_drop, List.length_append, huL_len, List.length_replicate]
      congr 1; omega
    have hw₀_sub : w₀.toFinset ⊆ T := fun x hx ↦ by
      rw [← hu_set, List.mem_toFinset]
      have hx' := List.mem_toFinset.mp hx
      simp only [w₀, List.mem_append, List.mem_replicate] at hx'
      rcases hx' with (hL | ⟨_, rfl⟩) | hR
      · exact List.mem_of_mem_take hL
      · exact List.get_mem _ _
      · exact List.mem_of_mem_drop hR
    have hw₀_c' : ∀ j : Fin w₀.length, w₀.get j = c' ↔ p_nat ≤ j.val ∧ j.val < p_nat + r := by
      intro j
      refine ⟨fun hj ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [List.get_eq_getElem]; exact hw₀_mid h1 h2⟩
      by_contra hnot
      by_cases hlt : j.val < p_nat
      · have heq : u[j.val]'(by omega) = c' := by rw [← hw₀_lt hlt, ← List.get_eq_getElem]; exact hj
        have := congrArg Fin.val ((hu_uniq ⟨j.val, by omega⟩).mp
          (by simpa [List.get_eq_getElem] using heq))
        dsimp only [p] at this; omega
      · have heq : u[j.val - r + 1]'(by omega) = c' := by
          rw [← hw₀_gt (by omega) j.isLt, ← List.get_eq_getElem]; exact hj
        have := congrArg Fin.val ((hu_uniq ⟨j.val - r + 1, by omega⟩).mp
          (by simpa [List.get_eq_getElem] using heq))
        dsimp only [p] at this; omega
    have hval_eq : ∀ (f : PatternOccEmbedding v w₀) (i : Fin v.length),
        w₀.get (f i) = u.get (i.cast hu_len.symm) := fun f i ↦ by
      let w_f : List (Fin k) := List.ofFn fun t : Fin v.length ↦ w₀.get (f t)
      have hwf_mem : w_f ∈ patternInstances v k := ofFn_get_mem_patternInstances f
      have hwf_sub : w_f.toFinset ⊆ T := fun x hx ↦ by
        obtain ⟨t, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hx)
        exact hw₀_sub (List.mem_toFinset.mpr (List.get_mem _ _))
      have hwf_eq : w_f = u := patternInstances_eq_of_toFinset_eq hwf_mem hu_mem <|
        (Finset.eq_of_subset_of_card_le hwf_sub
          ((card_toFinset_of_mem_patternInstances hwf_mem).trans hT_card.symm).ge).trans hu_set.symm
      have hget := congrArg (fun l : List (Fin k) ↦ l[i.val]?) hwf_eq
      rw [List.getElem?_eq_getElem (by simp [w_f]), List.getElem?_eq_getElem (by omega),
        Option.some.injEq] at hget
      simpa [w_f, List.get_eq_getElem] using hget
    let buildEmb : Fin r → PatternOccEmbedding v w₀ := fun t ↦
      let fn : Fin v.length → Fin w₀.length := fun i ↦
        if i.val < p_nat then ⟨i.val, by omega⟩
        else if i.val = p_nat then ⟨p_nat + t.val, by omega⟩
        else ⟨i.val + r - 1, by omega⟩
      have hfn_sm : StrictMono fn := fun i j hij ↦ by
        change (fn i).val < (fn j).val; dsimp only [fn]; split_ifs <;> dsimp only <;> omega
      have hfn_get : ∀ i : Fin v.length, w₀.get (fn i) = u.get (i.cast hu_len.symm) := fun i ↦ by
        rw [List.get_eq_getElem, List.get_eq_getElem]; dsimp only [fn]; split_ifs with h1 h2
        · simpa using hw₀_lt h1
        · obtain rfl : i = p := Fin.ext h2
          simpa [c', List.get_eq_getElem] using hw₀_mid (j := p_nat + t.val) (by omega) (by omega)
        · have hsub : i.val + r - 1 - r + 1 = i.val := by omega
          simpa [hsub] using hw₀_gt (j := i.val + r - 1) (by omega) (by omega)
      { toOrderEmbedding := OrderEmbedding.ofStrictMono fn hfn_sm
        orderIso_values := fun i j ↦ by
          change w₀.get (fn i) < w₀.get (fn j) ↔ v.get i < v.get j
          rw [hfn_get i, hfn_get j]; exact hiso i j }
    have hbij : Function.Bijective buildEmb := by
      refine ⟨fun t₁ t₂ h ↦ Fin.ext ?_, fun f ↦ ?_⟩
      · have hp_eq := congrArg (fun e : PatternOccEmbedding v w₀ ↦ (e p).val) h
        change (if p_nat < p_nat then (⟨p_nat, _⟩ : Fin w₀.length)
          else if p_nat = p_nat then ⟨p_nat + t₁.val, _⟩ else _).val =
          (if p_nat < p_nat then (⟨p_nat, _⟩ : Fin w₀.length)
          else if p_nat = p_nat then ⟨p_nat + t₂.val, _⟩ else _).val at hp_eq
        simpa using hp_eq
      · have hfp := (hw₀_c' (f p)).mp (hval_eq f p)
        have hnot_mid : ∀ i : Fin v.length, i ≠ p → ¬ (p_nat ≤ (f i).val ∧ (f i).val < p_nat + r) :=
          fun i hne ↦ mt (hw₀_c' (f i)).mpr (by rw [hval_eq f i]; exact (hu_uniq i).not.mpr hne)
        have hlt_side : ∀ (j : ℕ) (hj : j < p_nat), (f ⟨j, by omega⟩).val = j := by
          have hsm := strictMono_nat_eq_id (m := p_nat)
            (g := fun j ↦ if hj : j < v.length then (f ⟨j, hj⟩).val else 0)
            (fun a b ha hb hab ↦ by
              simp only [show a < v.length by omega, show b < v.length by omega, ↓reduceDIte]
              exact f.strictMono (Fin.lt_def.mpr hab))
            (fun a ha ↦ by
              have ha' : a < v.length := by omega
              simp only [ha', ↓reduceDIte]
              have hlt_p : (f ⟨a, ha'⟩).val < (f p).val := f.strictMono (Fin.lt_def.mpr ha)
              have hnm := hnot_mid ⟨a, ha'⟩ fun heq ↦ by
                have := congrArg Fin.val heq; dsimp [p] at this; omega
              omega)
          intro j hj; simpa [show j < v.length by omega] using hsm j hj
        have hgt_side : ∀ (j : ℕ) (hj : j < v.length - (p_nat + 1)),
            (f ⟨p_nat + 1 + j, by omega⟩).val - (p_nat + r) = j := by
          have hsm := strictMono_nat_eq_id (m := v.length - (p_nat + 1))
            (g := fun j ↦ if hj : p_nat + 1 + j < v.length then
              (f ⟨p_nat + 1 + j, hj⟩).val - (p_nat + r) else 0)
            (fun a b ha hb hab ↦ by
              have ha' : p_nat + 1 + a < v.length := by omega
              have hb' : p_nat + 1 + b < v.length := by omega
              simp only [ha', hb', ↓reduceDIte]
              have hgt_p : (f p).val < (f ⟨p_nat + 1 + a, ha'⟩).val :=
                f.strictMono (Fin.lt_def.mpr (by dsimp [p]; omega))
              have hnm := hnot_mid ⟨p_nat + 1 + a, ha'⟩ fun heq ↦ by
                have := congrArg Fin.val heq; dsimp [p] at this; omega
              have hlt_ab : (f ⟨p_nat + 1 + a, ha'⟩).val < (f ⟨p_nat + 1 + b, hb'⟩).val :=
                f.strictMono (Fin.lt_def.mpr (by dsimp only; omega))
              omega)
            (fun a ha ↦ by
              have ha' : p_nat + 1 + a < v.length := by omega
              simp only [ha', ↓reduceDIte]
              have := (f ⟨p_nat + 1 + a, ha'⟩).isLt; omega)
          intro j hj; simpa [show p_nat + 1 + j < v.length by omega] using hsm j hj
        refine ⟨⟨(f p).val - p_nat, by omega⟩, PatternOccEmbedding.ext fun i ↦ Fin.ext ?_⟩
        change (if i.val < p_nat then (⟨i.val, _⟩ : Fin w₀.length)
          else if i.val = p_nat then ⟨p_nat + ((f p).val - p_nat), _⟩
          else ⟨i.val + r - 1, _⟩).val = (f i).val
        split_ifs with h1 h2 <;> dsimp only
        · exact (hlt_side i.val h1).symm
        · obtain rfl : i = p := Fin.ext h2; omega
        · have hgt_p : (f p).val < (f i).val := f.strictMono (Fin.lt_def.mpr (by dsimp [p]; omega))
          have hnm := hnot_mid i fun heq ↦ by
            have := congrArg Fin.val heq; dsimp [p] at this; omega
          have hsub := hgt_side (i.val - (p_nat + 1)) (by omega)
          have hfin : (⟨p_nat + 1 + (i.val - (p_nat + 1)), by omega⟩ : Fin v.length) = i :=
            Fin.ext (by dsimp only; omega)
          rw [hfin] at hsub; omega
    refine ⟨w₀.length, Finset.card_pos.mpr ⟨w₀, mem_exactOccWords.mpr
      ⟨mem_wordsOn.mpr ⟨rfl, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩⟩⟩
    rw [patternOccCount_eq_card_fintype, ← Fintype.card_of_bijective hbij, Fintype.card_fin]

/-- Unconditional growth rate for patterns containing a simple letter (multiplicity `1`): for every
`v.toFinset.card ≤ k` and every `r : ℕ`, the `n`-th root of `(exactOccWords v r Finset.univ n).card`
converges to `v.toFinset.card - 1`. -/
theorem tendsto_card_exactOccWords_rpow_of_count_eq_one {v : List α}
    (hc : ∃ c ∈ v, v.count c = 1) {k : ℕ} (hdk : v.toFinset.card ≤ k) (r : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ) ^ ((n : ℝ)⁻¹))
      Filter.atTop (nhds ((v.toFinset.card - 1 : ℕ) : ℝ)) := by
  rcases hc with ⟨c, hc_mem, hc_cnt⟩
  exact (tendsto_card_exactOccWords_rpow_iff_general (List.ne_nil_of_mem hc_mem) hdk r).mpr
    (Or.inr (exists_exactOccWords_of_count_eq_one ⟨c, hc_mem, hc_cnt⟩ hdk r))

/-- Unconditional growth rate for nonempty duplicate-free patterns (in particular, permutation
patterns): for every `v.toFinset.card ≤ k` and every `r : ℕ`, the `n`-th root of
`(exactOccWords v r Finset.univ n).card` converges to `v.toFinset.card - 1`. -/
theorem tendsto_card_exactOccWords_rpow_of_nodup {v : List α} (hv : v ≠ []) (hnodup : v.Nodup)
    {k : ℕ} (hdk : v.toFinset.card ≤ k) (r : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ) ^ ((n : ℝ)⁻¹))
      Filter.atTop (nhds ((v.toFinset.card - 1 : ℕ) : ℝ)) :=
  have hc_mem : v[0]'(List.length_pos_of_ne_nil hv) ∈ v := List.getElem_mem _
  tendsto_card_exactOccWords_rpow_of_count_eq_one
    ⟨v[0]'(List.length_pos_of_ne_nil hv), hc_mem, List.count_eq_one_of_mem hnodup hc_mem⟩ hdk r

end GrowthRates

end Papers.arxiv_2102_00443
