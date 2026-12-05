module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Gayfulin, "On the derivative of the
   Minkowski question-mark function", arXiv:2107.00461, https://arxiv.org/abs/2107.00461, DOI:
   https://doi.org/10.1070/im9039. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Continuant
public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import Papers.arxiv_2107_00461.ContinuantBounds
public import Papers.arxiv_2107_00461.Defs

/-!
# Digit Elimination and Deviation Lower Bounds

This module formalizes Lemmas 3.5, 3.8, and 3.9 of Dmitry Gayfulin, *On the derivative of the
Minkowski question-mark function* (`arXiv:2107.00461`) in terms of the vanishing continuant-ratio
criterion `⟨A_t⟩ / (√2)^{S_x(t)} → 0`:

- Lemma 3.5 (`\label{greaterzero}`): `lemma_greaterzero_of_tendsto`, showing that the linear
  deviation `φ⁽¹⁾_x(t)` is eventually strictly positive.
- Lemma 3.8 (`\label{no2345}`): `lemma_no2345_of_tendsto`, eliminating partial quotients in
  `{2, ..., 11}` via iterated two-state carry transfers paired with `lemma_unitvar` and
  continuant entry monotonicity to produce an irrational `y ∈ (0, 1)` with digits in
  `{1} ∪ [12, ∞)`, vanishing continuant ratio, and `φ⁽¹⁾_y(i) ≤ φ⁽¹⁾_x(i)`.
- Lemma 3.9 (`\label{aquxfoll}`): `lemma_aquxfoll_of_tendsto`, showing that once all partial
  quotients lie in `{1} ∪ [12, ∞)`, one has `3 w(A_t) < φ⁽¹⁾_x(t)` for all large `t`.

All proofs use standard Lean axioms only.

## Main declarations

- `Papers.«arxiv-2107.00461».lemma_greaterzero_of_tendsto`
- `Papers.«arxiv-2107.00461».lemma_no2345_of_tendsto`
- `Papers.«arxiv-2107.00461».lemma_aquxfoll_of_tendsto`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.00461`), Section 3.2
(Lemma 3.5 `\label{greaterzero}`) and Section 3.3 (Lemma 3.8 `\label{no2345}`, Lemma 3.9
`\label{aquxfoll}`).
-/

public section

namespace Papers.arxiv_2107_00461

open Real GenContFract

/-! ### Asymptotic Ratio Helpers and Lemma 3.5 (`lemma_greaterzero_of_tendsto`) -/

private theorem eventually_ratio_lt_half {x : ℝ}
    (hlim : Filter.Tendsto
      (fun t : ℕ ↦ ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) /
        (Real.sqrt 2) ^ (partialQuotSum x t))
      Filter.atTop (nhds 0)) :
    ∃ T : ℕ, ∀ t ≥ T,
      ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) /
        (Real.sqrt 2) ^ (partialQuotSum x t) < 1 / 2 := by
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num)
  refine ⟨T, fun t ht ↦ ?_⟩
  have hdist := hT t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  exact hdist

private theorem rpow_partialQuotSum_eq (x : ℝ) (t : ℕ) :
    (Real.sqrt 2) ^ (partialQuotSum x t) =
      Real.goldenRatio ^ t * (Real.sqrt 2) ^ (phi1 x t) := by
  have hsq : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsum : ((partialQuotSum x t : ℕ) : ℝ) = kappa1 * (t : ℝ) + phi1 x t := by
    rw [phi1_def]
    ring
  rw [← Real.rpow_natCast (Real.sqrt 2) (partialQuotSum x t), hsum, Real.rpow_add hsq,
    sqrt_two_rpow_kappa1_mul_nat]

private theorem lt_of_rpow_sqrt_two_lt {u v : ℝ}
    (h : (Real.sqrt 2) ^ u < (Real.sqrt 2) ^ v) : u < v := by
  by_contra hle
  push Not at hle
  have h1_lt_sq : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hrpow_le : (Real.sqrt 2) ^ v ≤ (Real.sqrt 2) ^ u :=
    Real.rpow_le_rpow_of_exponent_le h1_lt_sq.le hle
  linarith

private theorem lt_rpow_phi1_of_bound {x c : ℝ} {t : ℕ}
    (hlow : (1 / 2 : ℝ) * Real.goldenRatio ^ t * c ≤
      ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ))
    (hlt : ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) /
      (Real.sqrt 2) ^ (partialQuotSum x t) < 1 / 2) :
    c < (Real.sqrt 2) ^ (phi1 x t) := by
  have hsq_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hden_pos : 0 < (Real.sqrt 2) ^ (partialQuotSum x t) := pow_pos hsq_pos _
  have hphi_pos : 0 < Real.goldenRatio ^ t := pow_pos Real.goldenRatio_pos t
  have hrpow_pos : 0 < (Real.sqrt 2) ^ (phi1 x t) := Real.rpow_pos_of_pos hsq_pos _
  have hmid : (1 / 2 : ℝ) * c / (Real.sqrt 2) ^ (phi1 x t) < 1 / 2 := by
    calc
      (1 / 2 : ℝ) * c / (Real.sqrt 2) ^ (phi1 x t)
          = ((1 / 2 : ℝ) * Real.goldenRatio ^ t * c) /
              (Real.goldenRatio ^ t * (Real.sqrt 2) ^ (phi1 x t)) := by
            field_simp [hphi_pos.ne', hrpow_pos.ne']
      _ = ((1 / 2 : ℝ) * Real.goldenRatio ^ t * c) / (Real.sqrt 2) ^ (partialQuotSum x t) := by
            rw [rpow_partialQuotSum_eq]
      _ ≤ ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) /
            (Real.sqrt 2) ^ (partialQuotSum x t) :=
            div_le_div_of_nonneg_right hlow hden_pos.le
      _ < 1 / 2 := hlt
  rw [div_lt_iff₀ hrpow_pos] at hmid
  linarith

/-- Lemma 3.5 (`\label{greaterzero}`): if `x ∈ (0, 1)` is irrational and its continuant ratio
`⟨A_t⟩ / (√2)^{S_x(t)}` tends to `0`, then `φ⁽¹⁾_x(t) > 0` for all sufficiently large `t`. -/
theorem lemma_greaterzero_of_tendsto {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x)
    (hlim : Filter.Tendsto
      (fun t : ℕ ↦ ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) /
        (Real.sqrt 2) ^ (partialQuotSum x t))
      Filter.atTop (nhds 0)) :
    ∃ T : ℕ, ∀ t ≥ T, 0 < phi1 x t := by
  obtain ⟨T, hT⟩ := eventually_ratio_lt_half hlim
  refine ⟨T, fun t ht ↦ ?_⟩
  have hA : ∀ a ∈ cfPrefix x t, 1 ≤ a :=
    fun a ha ↦ one_le_of_mem_cfPrefix hx0.le hx1 hirr ha
  have hcont := half_goldenRatio_pow_lt_continuant hA
  rw [cfPrefix_length] at hcont
  have h1_lt : (1 : ℝ) < (Real.sqrt 2) ^ (phi1 x t) :=
    lt_rpow_phi1_of_bound (by simpa [mul_one] using hcont.le) (hT t ht)
  exact lt_of_rpow_sqrt_two_lt (by simpa using h1_lt)

/-! ### Two-State Carry Automaton and Lemma 3.8 (`lemma_no2345_of_tendsto`) -/

private theorem continuant_mono_mid (A B : List ℕ) {x y : ℕ} (hxy : x ≤ y) :
    GenContFract.continuant (A ++ [x] ++ B) ≤ GenContFract.continuant (A ++ [y] ++ B) := by
  rw [continuant_split_mid A B x, continuant_split_mid A B y]
  have hmul : x * GenContFract.continuant A * GenContFract.continuant B ≤
      y * GenContFract.continuant A * GenContFract.continuant B :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hxy)
  omega

private def prefixList (a : ℕ → ℕ) (t : ℕ) : List ℕ :=
  (List.range t).map fun i ↦ a (i + 1)

private def prefixSum (a : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range t, a (i + 1)

private def carrying (a : ℕ → ℕ) (k : ℕ) : ℕ → Bool
  | 0 => false
  | n + 1 => if carrying a k n then decide (a (n + 1) = 1) else decide (a (n + 1) = k)

private def elimDigit (a : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if carrying a k n then
      if a (n + 1) = 1 then 1 else a (n + 1) + (k - 1)
    else
      if a (n + 1) = k then 1 else a (n + 1)

private theorem elimDigit_pos_cond {a : ℕ → ℕ} {k : ℕ} (hk : 2 ≤ k)
    (ha : ∀ n, 1 ≤ n → a n = 1 ∨ k ≤ a n) :
    ∀ n, 1 ≤ n → elimDigit a k n = 1 ∨ k + 1 ≤ elimDigit a k n := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hm := ha (m + 1) (by omega)
  dsimp only [elimDigit]
  cases carrying a k m with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · left; rfl
    · rcases hm with h1 | hk_le
      · left; exact h1
      · right; omega
  | true =>
    simp only [↓reduceIte]
    split_ifs with h
    · left; rfl
    · rcases hm with h1 | hk_le
      · exact absurd h1 h
      · right; omega

private theorem prefixSum_elimDigit_add_carry (a : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    prefixSum (elimDigit a k) t + (if carrying a k t then k - 1 else 0) = prefixSum a t := by
  induction t with
  | zero => simp [prefixSum, carrying]
  | succ t ih =>
    simp only [prefixSum, Finset.sum_range_succ] at ih ⊢
    by_cases hc : carrying a k t = true
    · simp only [carrying, elimDigit, hc, ↓reduceIte] at ih ⊢
      by_cases h1 : a (t + 1) = 1 <;> simp [h1] <;> omega
    · have hcf : carrying a k t = false := Bool.eq_false_iff.mpr hc
      simp only [carrying, elimDigit, hcf, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      by_cases hk1 : a (t + 1) = k <;> simp [hk1] <;> omega

private def hybridList (a b : ℕ → ℕ) (t s : ℕ) : List ℕ :=
  (List.range t).map fun i ↦ if i < s then b (i + 1) else a (i + 1)

private theorem hybridList_zero (a b : ℕ → ℕ) (t : ℕ) :
    hybridList a b t 0 = prefixList a t := by
  simp [hybridList, prefixList]

private theorem hybridList_self (a b : ℕ → ℕ) (t : ℕ) :
    hybridList a b t t = prefixList b t := by
  refine List.map_congr_left fun i hi ↦ ?_
  rw [List.mem_range] at hi
  simp [hi]

private theorem hybridList_succ_eq (a b : ℕ → ℕ) {t s : ℕ} (h : b (s + 1) = a (s + 1)) :
    hybridList a b t (s + 1) = hybridList a b t s := by
  refine List.map_congr_left fun i _ ↦ ?_
  split_ifs with h1 h2 h3
  · rfl
  · have his : i = s := by omega
    subst his
    exact h
  · omega
  · rfl

private theorem map_range_split_three {α : Type*} (f : ℕ → α) {s t : ℕ} (hst : s < t) :
    (List.range t).map f =
      (List.range s).map f ++ [f s] ++
        ((List.range (t - (s + 1))).map fun i ↦ f (s + 1 + i)) := by
  have ht : t = (s + 1) + (t - (s + 1)) := by omega
  conv_lhs => rw [ht, List.range_add, List.range_succ]
  simp only [List.map_append, List.map_singleton, List.map_map, Function.comp_def]

private theorem map_range_split_five {α : Type*} (f : ℕ → α) {s d t : ℕ} (hsdt : s + d + 2 ≤ t) :
    (List.range t).map f =
      (List.range s).map f ++ [f s] ++
        ((List.range d).map fun i ↦ f (s + 1 + i)) ++
        [f (s + d + 1)] ++
        ((List.range (t - (s + d + 2))).map fun i ↦ f (s + d + 2 + i)) := by
  have h1 : List.range t =
      List.range (s + d + 2) ++ (List.range (t - (s + d + 2))).map ((s + d + 2) + ·) := by
    rw [← List.range_add, show (s + d + 2) + (t - (s + d + 2)) = t by omega]
  have h2 : List.range (s + d + 2) = List.range (s + d + 1) ++ [s + d + 1] :=
    List.range_succ
  have h3 : List.range (s + d + 1) =
      List.range (s + 1) ++ (List.range d).map ((s + 1) + ·) := by
    rw [← List.range_add, show (s + 1) + d = s + d + 1 by omega]
  have h4 : List.range (s + 1) = List.range s ++ [s] := List.range_succ
  rw [h1, h2, h3, h4]
  simp only [List.map_append, List.map_singleton, List.map_map, Function.comp_def]

private theorem map_range_eq_replicate_one {f : ℕ → ℕ} {d : ℕ} (hf : ∀ i < d, f i = 1) :
    (List.range d).map f = List.replicate d 1 := by
  refine List.ext_getElem (by simp) fun i _ hi2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
  rw [List.length_replicate] at hi2
  exact hf i hi2

private theorem hybridList_eq_five {a b : ℕ → ℕ} {s d t u : ℕ}
    (hsdt : s + d + 2 ≤ t) (hsu : s ≤ u) (hur : u ≤ s + d + 2)
    (hmid : ∀ i < d,
      (if s + 1 + i < u then b (s + 1 + i + 1) else a (s + 1 + i + 1)) = 1) :
    hybridList a b t u =
      prefixList b s ++ [if s < u then b (s + 1) else a (s + 1)] ++ List.replicate d 1 ++
        [if s + d + 1 < u then b (s + d + 1 + 1) else a (s + d + 1 + 1)] ++
        ((List.range (t - (s + d + 2))).map fun i ↦ a (s + d + 2 + i + 1)) := by
  rw [hybridList, map_range_split_five _ hsdt]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        exact List.map_congr_left fun i hi ↦ by
          rw [List.mem_range] at hi
          simp [show i < u by omega]
      · exact map_range_eq_replicate_one hmid
  · exact List.map_congr_left fun i _ ↦ by
      simp [show ¬ (s + d + 2 + i < u) by omega]

private theorem hybridList_eq_three {a b : ℕ → ℕ} {s t u : ℕ}
    (hst : s < t) (hsu : s ≤ u)
    (htail : ∀ i < t - (s + 1),
      (if s + 1 + i < u then b (s + 1 + i + 1) else a (s + 1 + i + 1)) = 1) :
    hybridList a b t u =
      prefixList b s ++ [if s < u then b (s + 1) else a (s + 1)] ++
        List.replicate (t - (s + 1)) 1 := by
  rw [hybridList, map_range_split_three _ hst]
  congr 1
  · congr 1
    exact List.map_congr_left fun i hi ↦ by
      rw [List.mem_range] at hi
      simp [show i < u by omega]
  · exact map_range_eq_replicate_one htail

private theorem carrying_true_run {a : ℕ → ℕ} {k s : ℕ}
    (hcs : carrying a k s = false) (hsk : a (s + 1) = k) :
    ∀ m, (∀ j, s + 1 < j → j ≤ s + 1 + m → a j = 1) → carrying a k (s + 1 + m) = true := by
  intro m hm
  induction m with
  | zero =>
    simp [carrying, hcs, hsk]
  | succ m ih =>
    have ihm := ih fun j hj1 hj2 ↦ hm j hj1 (by omega)
    have ha1 : a (s + 1 + m + 1) = 1 := hm (s + 1 + m + 1) (by omega) (by omega)
    rw [show s + 1 + (m + 1) = (s + 1 + m) + 1 by omega]
    simp [carrying, ihm, ha1]

private theorem elimDigit_true_run {a : ℕ → ℕ} {k s m : ℕ}
    (hcs : carrying a k s = false) (hsk : a (s + 1) = k)
    (hones : ∀ j, s + 1 < j → j ≤ s + 1 + m → a j = 1) :
    ∀ i < m, elimDigit a k (s + 2 + i) = 1 := by
  intro i hi
  have hcarry_i : carrying a k (s + 1 + i) = true :=
    carrying_true_run hcs hsk i fun j hj1 hj2 ↦ hones j hj1 (by omega)
  have ha_i : a (s + 1 + i + 1) = 1 := hones (s + 1 + i + 1) (by omega) (by omega)
  rw [show s + 2 + i = (s + 1 + i) + 1 by omega]
  simp [elimDigit, hcarry_i, ha_i]

private theorem continuant_prefixList_elimDigit_le {a : ℕ → ℕ} {k : ℕ} (hk : 2 ≤ k)
    (ha : ∀ n, 1 ≤ n → a n = 1 ∨ k ≤ a n) (t : ℕ) :
    GenContFract.continuant (prefixList (elimDigit a k) t) ≤
      GenContFract.continuant (prefixList a t) := by
  classical
  let b := elimDigit a k
  have hb_pos : ∀ n, 1 ≤ n → 1 ≤ b n := by
    intro n hn
    dsimp only [b]
    rcases elimDigit_pos_cond hk ha n hn with h1 | hle <;> omega
  have ha_pos : ∀ n, 1 ≤ n → 1 ≤ a n := fun n hn ↦ by
    rcases ha n hn with h1 | hle <;> omega
  have hmain : ∀ n, ∀ s ≤ t, t - s = n → carrying a k s = false →
      GenContFract.continuant (prefixList b t) ≤
        GenContFract.continuant (hybridList a b t s) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s hst hts hcs
      rcases eq_or_lt_of_le hst with rfl | hslt
      · rw [hybridList_self]
      · by_cases hsk : a (s + 1) = k
        · have hb_s1 : b (s + 1) = 1 := by simp [b, elimDigit, hcs, hsk]
          by_cases hex : ∃ r, s + 1 < r ∧ r ≤ t ∧ 1 < a r
          · let r := Nat.find hex
            have hr_spec : s + 1 < r ∧ r ≤ t ∧ 1 < a r := Nat.find_spec hex
            have hsr : s + 1 < r := hr_spec.1
            have hrt : r ≤ t := hr_spec.2.1
            have har : 1 < a r := hr_spec.2.2
            have hr_min : ∀ j, j < r → ¬ (s + 1 < j ∧ j ≤ t ∧ 1 < a j) :=
              fun j hj ↦ Nat.find_min hex hj
            have hones : ∀ j, s + 1 < j → j < r → a j = 1 := by
              intro j hj1 hj2
              have hnot := hr_min j hj2
              have hj_pos : 1 ≤ a j := ha_pos j (by omega)
              omega
            let d := r - (s + 2)
            have hr_eq : r = s + d + 2 := by omega
            have hsdt : s + d + 2 ≤ t := by omega
            have hcarry_pred : carrying a k (s + 1 + d) = true :=
              carrying_true_run hcs hsk d fun j hj1 hj2 ↦ hones j hj1 (by omega)
            have har_ne1 : a (s + 1 + d + 1) ≠ 1 := by
              rw [show s + 1 + d + 1 = r by omega]
              omega
            have hcarry_r : carrying a k r = false := by
              rw [show r = (s + 1 + d) + 1 by omega]
              simp [carrying, hcarry_pred, har_ne1]
            have hb_r : b r = a r + (k - 1) := by
              rw [show r = (s + 1 + d) + 1 by omega]
              simp [b, elimDigit, hcarry_pred, har_ne1]
            have hones_b : ∀ i < d, b (s + 2 + i) = 1 :=
              elimDigit_true_run hcs hsk fun j hj1 hj2 ↦ hones j hj1 (by omega)
            let A : List ℕ := prefixList b s
            let B : List ℕ := List.replicate d 1
            let C : List ℕ := (List.range (t - (s + d + 2))).map fun i ↦ a (s + d + 2 + i + 1)
            have hs_split : hybridList a b t s = A ++ [k] ++ B ++ [a r] ++ C := by
              rw [hybridList_eq_five hsdt le_rfl (by omega) fun i hi ↦ by
                simp only [show ¬ (s + 1 + i < s) by omega, ↓reduceIte]
                exact hones (s + 1 + i + 1) (by omega) (by omega)]
              simp [A, B, C, hsk, show ¬ (s + d + 1 < s) by omega,
                show s + d + 1 + 1 = r by omega]
            have hr_split : hybridList a b t r = A ++ [1] ++ B ++ [a r + k - 1] ++ C := by
              rw [hr_eq, hybridList_eq_five hsdt (by omega) le_rfl fun i hi ↦ by
                simp only [show s + 1 + i < s + d + 2 by omega, ↓reduceIte,
                  show s + 1 + i + 1 = s + 2 + i by omega]
                exact hones_b i hi]
              simp only [show s < s + d + 2 by omega, show s + d + 1 < s + d + 2 by omega,
                ↓reduceIte]
              simp [A, B, C, hb_s1, show s + d + 1 + 1 = r by omega,
                show b r = a r + k - 1 by omega]
            have hA : ∀ x ∈ A, 1 ≤ x := by
              intro x hx
              simp only [A, prefixList, List.mem_map, List.mem_range] at hx
              obtain ⟨i, _, rfl⟩ := hx
              exact hb_pos (i + 1) (by omega)
            have hk_le_ar : k ≤ a r := by
              rcases ha r (by omega) with h1 | hle <;> [omega; exact hle]
            have hunit : GenContFract.continuant (hybridList a b t r) ≤
                GenContFract.continuant (hybridList a b t s) := by
              rw [hr_split, hs_split]
              exact lemma_unitvar hA (List.reverse_replicate) (by omega : 1 ≤ k) hk_le_ar
            exact (ih (t - r) (by omega) r hrt rfl hcarry_r).trans hunit
          · have hones : ∀ j, s + 1 < j → j ≤ t → a j = 1 := by
              intro j hj1 hj2
              have hnot : ¬ (1 < a j) := fun hgt ↦ hex ⟨j, hj1, hj2, hgt⟩
              have hj_pos : 1 ≤ a j := ha_pos j (by omega)
              omega
            have hones_b : ∀ i < t - (s + 1), b (s + 2 + i) = 1 :=
              elimDigit_true_run hcs hsk fun j hj1 hj2 ↦ hones j hj1 (by omega)
            let A : List ℕ := prefixList b s
            let C : List ℕ := List.replicate (t - (s + 1)) 1
            have hs_split : hybridList a b t s = A ++ [k] ++ C := by
              rw [hybridList_eq_three hslt le_rfl fun i hi ↦ by
                simp only [show ¬ (s + 1 + i < s) by omega, ↓reduceIte]
                exact hones (s + 1 + i + 1) (by omega) (by omega)]
              simp [A, C, hsk]
            have ht_split : prefixList b t = A ++ [1] ++ C := by
              rw [← hybridList_self a b t, hybridList_eq_three hslt hslt.le fun i hi ↦ by
                simp only [show s + 1 + i < t by omega, ↓reduceIte,
                  show s + 1 + i + 1 = s + 2 + i by omega]
                exact hones_b i hi]
              simp [A, C, hslt, hb_s1]
            rw [ht_split, hs_split]
            exact continuant_mono_mid A C (by omega : 1 ≤ k)
        · have hcarry_succ : carrying a k (s + 1) = false := by
            simp [carrying, hcs, hsk]
          have hb_succ : b (s + 1) = a (s + 1) := by
            simp [b, elimDigit, hcs, hsk]
          have hhyb : hybridList a b t (s + 1) = hybridList a b t s :=
            hybridList_succ_eq a b hb_succ
          rw [← hhyb]
          exact ih (t - (s + 1)) (by omega) (s + 1) (by omega) rfl hcarry_succ
  simpa [hybridList_zero] using hmain t 0 (Nat.zero_le t) (Nat.sub_zero t) rfl

private theorem elimStep_spec {a : ℕ → ℕ} {k : ℕ} (hk : 2 ≤ k)
    (ha : ∀ n, 1 ≤ n → a n = 1 ∨ k ≤ a n) :
    let b := elimDigit a k
    (∀ n, 1 ≤ n → b n = 1 ∨ k + 1 ≤ b n) ∧
    (∀ t, prefixSum b t ≤ prefixSum a t) ∧
    (∀ t, prefixSum a t ≤ prefixSum b t + (k - 1)) ∧
    (∀ t, GenContFract.continuant (prefixList b t) ≤ GenContFract.continuant (prefixList a t)) := by
  refine ⟨elimDigit_pos_cond hk ha, fun t ↦ ?_, fun t ↦ ?_,
    continuant_prefixList_elimDigit_le hk ha⟩
  · have hsum := prefixSum_elimDigit_add_carry a (by omega : 1 ≤ k) t
    omega
  · have hsum := prefixSum_elimDigit_add_carry a (by omega : 1 ≤ k) t
    split_ifs at hsum with hc <;> omega

private theorem elim_upto (n : ℕ) :
    ∀ a : ℕ → ℕ, (∀ i, 1 ≤ i → a i = 1 ∨ 2 ≤ a i) →
      ∃ b : ℕ → ℕ,
        (∀ i, 1 ≤ i → b i = 1 ∨ n + 2 ≤ b i) ∧
        (∀ t, prefixSum b t ≤ prefixSum a t) ∧
        (∃ C : ℕ, ∀ t, prefixSum a t ≤ prefixSum b t + C) ∧
        (∀ t, GenContFract.continuant (prefixList b t) ≤
          GenContFract.continuant (prefixList a t)) := by
  induction n with
  | zero =>
    intro a ha
    exact ⟨a, ha, fun _ ↦ le_rfl, ⟨0, fun _ ↦ by omega⟩, fun _ ↦ le_rfl⟩
  | succ n ih =>
    intro a ha
    obtain ⟨bm, hbm_dig, hbm_sum, ⟨Cm, hCm⟩, hbm_cont⟩ := ih a ha
    obtain ⟨hb_dig, hb_sum, hb_bnd, hb_cont⟩ := elimStep_spec (by omega : 2 ≤ n + 2) hbm_dig
    refine ⟨elimDigit bm (n + 2), ?_, fun t ↦ (hb_sum t).trans (hbm_sum t),
      ⟨Cm + (n + 1), fun t ↦ ?_⟩, fun t ↦ (hb_cont t).trans (hbm_cont t)⟩
    · intro i hi
      simpa [Nat.add_assoc] using hb_dig i hi
    · have h1 := hCm t
      have h2 := hb_bnd t
      omega

/-- Lemma 3.8 (`\label{no2345}`): if `x ∈ (0, 1)` is irrational and its continuant ratio
`⟨A_t⟩ / (√2)^{S_x(t)}` tends to `0`, then there exists an irrational `y ∈ (0, 1)` satisfying the
same asymptotic ratio limit, having all partial quotients equal to `1` or at least `12`, and
satisfying `φ⁽¹⁾_y(i) ≤ φ⁽¹⁾_x(i)` for all `i ≥ 1`. -/
theorem lemma_no2345_of_tendsto {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x)
    (hlim : Filter.Tendsto
      (fun t : ℕ ↦ ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) /
        (Real.sqrt 2) ^ (partialQuotSum x t))
      Filter.atTop (nhds 0)) :
    ∃ y : ℝ, 0 < y ∧ y < 1 ∧ Irrational y ∧
      Filter.Tendsto
        (fun t : ℕ ↦ ((GenContFract.continuant (cfPrefix y t) : ℕ) : ℝ) /
          (Real.sqrt 2) ^ (partialQuotSum y t))
        Filter.atTop (nhds 0) ∧
      (∀ i, 1 ≤ i → GenContFract.cfDigit y i = 1 ∨ 12 ≤ GenContFract.cfDigit y i) ∧
      (∀ i, 1 ≤ i → phi1 y i ≤ phi1 x i) := by
  have hx_one : ∀ i, 1 ≤ i → 1 ≤ GenContFract.cfDigit x i :=
    (GenContFract.irrational_iff_forall_one_le_cfDigit ⟨hx0.le, hx1⟩).mp hirr
  have hx_two : ∀ i, 1 ≤ i → GenContFract.cfDigit x i = 1 ∨ 2 ≤ GenContFract.cfDigit x i := by
    intro i hi
    have h := hx_one i hi
    omega
  obtain ⟨b, hb12, hb_sum, ⟨C, hb_bnd⟩, hb_cont⟩ := elim_upto 10 (GenContFract.cfDigit x) hx_two
  have hb_one : ∀ i, 1 ≤ i → 1 ≤ b i := fun i hi ↦ by
    rcases hb12 i hi with h1 | h12 <;> omega
  let y : ℝ := GenContFract.infEvalInt 0 b
  have hy0 : 0 < y := GenContFract.infEvalInt_zero_pos hb_one
  have hy1 : y < 1 := GenContFract.infEvalInt_zero_lt_one hb_one
  have hy_irr : Irrational y := GenContFract.irrational_infEvalInt 0 hb_one
  have hy_dig : ∀ i, 1 ≤ i → GenContFract.cfDigit y i = b i :=
    fun i hi ↦ GenContFract.cfDigit_infEvalInt_zero hb_one hi
  have hpref_y : ∀ t, cfPrefix y t = prefixList b t := fun t ↦ by
    rw [cfPrefix_def, prefixList]
    exact List.map_congr_left fun i _ ↦ hy_dig (i + 1) (by omega)
  have hpref_x : ∀ t, cfPrefix x t = prefixList (GenContFract.cfDigit x) t := fun t ↦ by
    rw [cfPrefix_def, prefixList]
  have hsum_y : ∀ t, partialQuotSum y t = prefixSum b t := fun t ↦ by
    rw [partialQuotSum_def, prefixSum]
    exact Finset.sum_congr rfl fun i _ ↦ hy_dig (i + 1) (by omega)
  have hsum_x : ∀ t, partialQuotSum x t = prefixSum (GenContFract.cfDigit x) t := fun t ↦ by
    rw [partialQuotSum_def, prefixSum]
  refine ⟨y, hy0, hy1, hy_irr, ?_, ?_, ?_⟩
  · have hsq_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have hupper : Filter.Tendsto
        (fun t : ℕ ↦ (Real.sqrt 2) ^ C *
          (((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) /
            (Real.sqrt 2) ^ (partialQuotSum x t)))
        Filter.atTop (nhds 0) := by
      simpa using hlim.const_mul ((Real.sqrt 2) ^ C)
    refine squeeze_zero (fun t ↦ by positivity) (fun t ↦ ?_) hupper
    have hcont_r : ((GenContFract.continuant (cfPrefix y t) : ℕ) : ℝ) ≤
        ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) := by
      rw [hpref_y t, hpref_x t]
      exact_mod_cast hb_cont t
    have hpow_le : (Real.sqrt 2) ^ (partialQuotSum x t) ≤
        (Real.sqrt 2) ^ (partialQuotSum y t) * (Real.sqrt 2) ^ C := by
      calc
        (Real.sqrt 2) ^ (partialQuotSum x t)
            ≤ (Real.sqrt 2) ^ (partialQuotSum y t + C) := by
              refine pow_le_pow_right₀ hsq_ge1 ?_
              rw [hsum_x t, hsum_y t]
              exact hb_bnd t
        _ = (Real.sqrt 2) ^ (partialQuotSum y t) * (Real.sqrt 2) ^ C := by rw [pow_add]
    have hden_x : 0 < (Real.sqrt 2) ^ (partialQuotSum x t) := pow_pos hsq_pos _
    have hden_y : 0 < (Real.sqrt 2) ^ (partialQuotSum y t) := pow_pos hsq_pos _
    have hinv : ((Real.sqrt 2) ^ (partialQuotSum y t))⁻¹ ≤
        (Real.sqrt 2) ^ C / (Real.sqrt 2) ^ (partialQuotSum x t) := by
      rw [le_div_iff₀ hden_x, inv_mul_le_iff₀ hden_y]
      linarith
    calc
      ((GenContFract.continuant (cfPrefix y t) : ℕ) : ℝ) / (Real.sqrt 2) ^ (partialQuotSum y t)
          ≤ ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) /
              (Real.sqrt 2) ^ (partialQuotSum y t) :=
            div_le_div_of_nonneg_right hcont_r hden_y.le
      _ = ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) *
            ((Real.sqrt 2) ^ (partialQuotSum y t))⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) *
            ((Real.sqrt 2) ^ C / (Real.sqrt 2) ^ (partialQuotSum x t)) :=
            mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
      _ = (Real.sqrt 2) ^ C *
            (((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) /
              (Real.sqrt 2) ^ (partialQuotSum x t)) := by ring
  · intro i hi
    rw [hy_dig i hi]
    exact hb12 i hi
  · intro i _
    rw [phi1_def, phi1_def, hsum_y i, hsum_x i]
    have hle : (prefixSum b i : ℝ) ≤ (prefixSum (GenContFract.cfDigit x) i : ℝ) := by
      exact_mod_cast hb_sum i
    linarith

/-! ### Deviation Bound for Large Partial Quotients and Lemma 3.9 (`lemma_aquxfoll_of_tendsto`) -/

private theorem three_pow_le_prod_map_div_four {L : List ℕ} (hL : ∀ d ∈ L, 12 ≤ d) :
    (3 : ℝ) ^ L.length ≤ (L.map fun (d : ℕ) ↦ (d : ℝ) / 4).prod := by
  induction L with
  | nil => simp
  | cons d rest ih =>
    have hd : 12 ≤ d := hL d List.mem_cons_self
    have hd3 : (3 : ℝ) ≤ (d : ℝ) / 4 := by
      have : (12 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hrest := ih fun r hr ↦ hL r (List.mem_cons_of_mem d hr)
    simp only [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
    exact mul_le_mul hd3 hrest (by positivity) (by positivity)

private theorem sqrt_two_pow_three_lt_three : (Real.sqrt 2) ^ (3 : ℕ) < 3 := by
  have hlt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    (Real.sqrt 2) ^ (3 : ℕ) = (Real.sqrt 2) ^ 2 * Real.sqrt 2 := by ring
    _ = 2 * Real.sqrt 2 := by rw [hsq]
    _ < 2 * (3 / 2) := by linarith
    _ = 3 := by norm_num

/-- Lemma 3.9 (`\label{aquxfoll}`): if `x ∈ (0, 1)` is irrational, satisfies the vanishing
continuant-ratio limit, and has every partial quotient equal to `1` or at least `12`, then
`3 w(A_t) < φ⁽¹⁾_x(t)` for all sufficiently large `t`. -/
theorem lemma_aquxfoll_of_tendsto {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x)
    (hlim : Filter.Tendsto
      (fun t : ℕ ↦ ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) /
        (Real.sqrt 2) ^ (partialQuotSum x t))
      Filter.atTop (nhds 0))
    (h12 : ∀ n, 1 ≤ n → GenContFract.cfDigit x n = 1 ∨ 12 ≤ GenContFract.cfDigit x n) :
    ∃ T : ℕ, ∀ t > T, 3 * (countGtOne (cfPrefix x t) : ℝ) < phi1 x t := by
  obtain ⟨T, hT⟩ := eventually_ratio_lt_half hlim
  refine ⟨T, fun t ht ↦ ?_⟩
  have hA : ∀ a ∈ cfPrefix x t, 1 ≤ a :=
    fun a ha ↦ one_le_of_mem_cfPrefix hx0.le hx1 hirr ha
  have hL : ∀ d ∈ gtOneList (cfPrefix x t), 12 ≤ d := by
    intro d hd
    obtain ⟨hd_mem, _⟩ := mem_gtOneList.mp hd
    rw [cfPrefix_def, List.mem_map] at hd_mem
    obtain ⟨i, _, rfl⟩ := hd_mem
    rcases h12 (i + 1) (by omega) with h1 | h12_ge
    · have := mem_gtOneList.mp hd; omega
    · exact h12_ge
  have hprod_le : (3 : ℝ) ^ countGtOne (cfPrefix x t) ≤
      ((gtOneList (cfPrefix x t)).map fun (d : ℕ) ↦ (d : ℝ) / 4).prod := by
    rw [countGtOne_def]
    exact three_pow_le_prod_map_div_four hL
  have hcont_ge := continuant_ge_prod_gtOne hA
  rw [cfPrefix_length] at hcont_ge
  have hlow : (1 / 2 : ℝ) * Real.goldenRatio ^ t * (3 : ℝ) ^ countGtOne (cfPrefix x t) ≤
      ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans hcont_ge
  have h3_lt : (3 : ℝ) ^ countGtOne (cfPrefix x t) < (Real.sqrt 2) ^ (phi1 x t) :=
    lt_rpow_phi1_of_bound hlow (hT t ht.le)
  have hpow_le : (Real.sqrt 2) ^ (3 * (countGtOne (cfPrefix x t) : ℝ)) ≤
      (3 : ℝ) ^ countGtOne (cfPrefix x t) := by
    calc
      (Real.sqrt 2) ^ (3 * (countGtOne (cfPrefix x t) : ℝ))
          = (Real.sqrt 2) ^ ((3 * countGtOne (cfPrefix x t) : ℕ) : ℝ) := by
            push_cast; rfl
      _ = (Real.sqrt 2) ^ (3 * countGtOne (cfPrefix x t)) := Real.rpow_natCast _ _
      _ = ((Real.sqrt 2) ^ (3 : ℕ)) ^ countGtOne (cfPrefix x t) := by rw [pow_mul]
      _ ≤ (3 : ℝ) ^ countGtOne (cfPrefix x t) :=
            pow_le_pow_left₀ (by positivity) sqrt_two_pow_three_lt_three.le _
  exact lt_of_rpow_sqrt_two_lt (lt_of_le_of_lt hpow_le h3_lt)

end Papers.arxiv_2107_00461
