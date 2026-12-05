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

public import PaperLib.Algebra.ContinuedFractions.MinkowskiQuestionMark
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2107_00461.Defs
public import Papers.arxiv_2107_00461.MediantBounds

/-!
# Increment Lemmas for Minkowski's Question-Mark Function

This module formalizes Section 3.1 (*Increment lemmas and their corollaries*) of Dmitry Gayfulin,
*On the derivative of the Minkowski question-mark function* (`arXiv:2107.00461`), proving the
Dushistova–Kan–Moshchevitin increment inequalities and Gayfulin's symmetric characterization of
vanishing derivative under standard Lean axioms:

- **Lower increment bound** (`lemma_derlemlow_strong`, `lemma_derlemlow`): for irrational
  `x ∈ (0, 1)` and sufficiently small `δ ≠ 0`, there exists `t` (arbitrarily large) such that
  `(?(x + δ) - ?(x)) / δ ≥ ⟨A_t⟩ ⟨A_{t-1}⟩ / 2^{S_x(t) + 4}`.
- **Upper increment bound** (`lemma_derlemup_strong`, `lemma_derlemup`): for irrational
  `x ∈ (0, 1)` and sufficiently small `δ ≠ 0`, there exists `t` (arbitrarily large) such that
  `(?(x + δ) - ?(x)) / δ ≤ ⟨A_t⟩^2 / 2^{S_x(t) - 2}`.
- **Symmetric zero-derivative characterization** (`lemma_derlemsym`): for irrational `x ∈ (0, 1)`,
  `?'(x) = 0` if and only if `⟨A_t⟩ / (√2)^{S_x(t)} → 0` as `t → ∞`.

## Main declarations

- `Papers.«arxiv-2107.00461».lemma_derlemlow_strong`
- `Papers.«arxiv-2107.00461».lemma_derlemlow`
- `Papers.«arxiv-2107.00461».lemma_derlemup_strong`
- `Papers.«arxiv-2107.00461».lemma_derlemup`
- `Papers.«arxiv-2107.00461».lemma_derlemsym`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.00461`), Section 3.1:
Lemma 3.1 (`\label{derlemlow}`, `\label{derlemloweq}`), Lemma 3.2 (`\label{derlemup}`,
`\label{derlemupeq}`), and Lemma 3.3 (`\label{derlemsym}`, `\label{derlemsymeq}`).
-/

public section

namespace Papers.arxiv_2107_00461

open Real GenContFract Filter Topology

/-! ### Private Helpers: Upper Increment Bound (Lemma 3.2) -/

private lemma two_pow_zpow_sub_two (S : ℕ) : (2 : ℝ) ^ ((S : ℤ) - 2) = (2 : ℝ) ^ S / 4 := by
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]; norm_num

private lemma medVal_slope_upper {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hirr : Irrational x) {t : ℕ} (ht : 1 ≤ t) (j : ℕ) :
    (minkowskiQuestionMark (medVal x t (j + 1)) - minkowskiQuestionMark (medVal x t j)) /
        (medVal x t (j + 1) - medVal x t j) ≤
      4 * (cfDenSeq (cfDigit x) t : ℝ) ^ 2 / (2 : ℝ) ^ (partialQuotSum x t) := by
  have hd : ∀ i, 1 ≤ i → 1 ≤ cfDigit x i := fun _ hi ↦ cfDigit_pos_of_irrational hx0 hx1 hirr hi
  set qt : ℝ := (cfDenSeq (cfDigit x) t : ℝ)
  set Q0 : ℝ := (medDen x t j : ℝ)
  set Q1 : ℝ := (medDen x t (j + 1) : ℝ)
  have hqt : 0 < qt := Nat.cast_pos.mpr (cfDenSeq_pos fun _ hk _ ↦ hd _ hk)
  have hqt1 : (cfDenSeq (cfDigit x) (t - 1) : ℝ) ≤ qt := by
    dsimp [qt]; exact_mod_cast cfDenSeq_mono (fun _ hk _ ↦ hd _ hk) (by omega)
  have hne : medVal x t j ≠ medVal x t (j + 1) := by
    rcases Nat.even_or_odd t with he | ho
    · exact ne_of_gt (medVal_strictAnti_of_even hx0 hx1 hirr ht he (Nat.lt_succ_self j))
    · exact ne_of_lt (medVal_strictMono_of_odd hx0 hx1 hirr ht ho (Nat.lt_succ_self j))
  have hQ0 : 0 < Q0 := Nat.cast_pos.mpr (medDen_pos hx0 hx1 hirr t j)
  have hQ1 : 0 < Q1 := Nat.cast_pos.mpr (medDen_pos hx0 hx1 hirr t (j + 1))
  rw [qm_slope_eq_abs_div hne, abs_minkowskiQuestionMark_medVal_succ_sub hx0 hx1 hirr ht j,
    medVal_succ_sub hx0 hx1 hirr ht j, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity)]
  rw [show (1 / (2 : ℝ) ^ (partialQuotSum x t + j)) / (1 / (Q1 * Q0)) =
      (Q1 * Q0 / (2 : ℝ) ^ j) / (2 : ℝ) ^ partialQuotSum x t by
    rw [pow_add]; field_simp [(by positivity : (2 : ℝ) ^ partialQuotSum x t ≠ 0),
      (by positivity : (2 : ℝ) ^ j ≠ 0), hQ0.ne', hQ1.ne']]
  rw [div_le_div_iff_of_pos_right (by positivity)]
  have hQj : Q0 ≤ ((j : ℝ) + 1) * qt := by dsimp [Q0, qt]; rw [medDen_def]; push_cast; nlinarith
  have hQj1 : Q1 ≤ ((j : ℝ) + 2) * qt := by dsimp [Q1, qt]; rw [medDen_def]; push_cast; nlinarith
  have hj_pow : ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ 4 * (2 : ℝ) ^ j := by
    have hnat : ∀ m : ℕ, (m + 1) * (m + 2) ≤ 4 * 2 ^ m := fun m ↦ by
      induction m with
      | zero => decide
      | succ k ih =>
        rcases k with _ | _ | k
        · decide
        · decide
        · rw [pow_succ 2 (k + 2)]; nlinarith
    exact_mod_cast hnat j
  calc
    Q1 * Q0 / (2 : ℝ) ^ j ≤ (((j : ℝ) + 2) * qt) * (((j : ℝ) + 1) * qt) / (2 : ℝ) ^ j := by gcongr
    _ = (((j : ℝ) + 1) * ((j : ℝ) + 2)) / (2 : ℝ) ^ j * qt ^ 2 := by ring
    _ ≤ (4 * (2 : ℝ) ^ j) / (2 : ℝ) ^ j * qt ^ 2 := by gcongr
    _ = 4 * qt ^ 2 := by field_simp [(by positivity : (2 : ℝ) ^ j ≠ 0)]

private lemma slope_x_medVal_upper {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hirr : Irrational x) {t : ℕ} (ht : 1 ≤ t) :
    ∀ k ≤ cfDigit x (t + 1) - 1,
      (minkowskiQuestionMark (medVal x t (cfDigit x (t + 1) - k)) - minkowskiQuestionMark x) /
          (medVal x t (cfDigit x (t + 1) - k) - x) ≤
        max (4 * (cfDenSeq (cfDigit x) t : ℝ) ^ 2 / (2 : ℝ) ^ (partialQuotSum x t))
            (4 * (cfDenSeq (cfDigit x) (t + 1) : ℝ) ^ 2 /
              (2 : ℝ) ^ (partialQuotSum x (t + 1))) := by
  intro k hk
  induction k with
  | zero =>
    rw [Nat.sub_zero, medVal_last hx0 hx1 hirr ht]
    exact le_max_of_le_right (convergent_slope_upper hx0 hx1 hirr (by omega))
  | succ k ih =>
    have ihk := ih (by omega)
    set r : ℕ := cfDigit x (t + 1) - (k + 1)
    rw [show cfDigit x (t + 1) - k = r + 1 by omega] at ihk
    refine mediant_chord_le ?_ ihk ?_
    · have hx_eq := eq_infEvalInt_of_irrational hx0 hx1 hirr
      have hd : ∀ i, 1 ≤ i → 1 ≤ cfDigit x i := fun _ hi ↦
        cfDigit_pos_of_irrational hx0 hx1 hirr hi
      rcases Nat.even_or_odd t with he | ho
      · left
        obtain ⟨m, hm⟩ := he.add_one
        have h1 : x < finEvalInt 0 (cfDigit x) (t + 1) := by
          have h := infEvalInt_lt_finEvalInt_odd (a₀ := 0) hd m; rwa [← hm, ← hx_eq] at h
        have h2 : finEvalInt 0 (cfDigit x) (t + 1) ≤ medVal x t (r + 1) := by
          rw [← medVal_last hx0 hx1 hirr ht]
          exact (medVal_strictAnti_of_even hx0 hx1 hirr ht he).antitone (by omega)
        exact ⟨lt_of_lt_of_le h1 h2,
          medVal_strictAnti_of_even hx0 hx1 hirr ht he (Nat.lt_succ_self r)⟩
      · right
        obtain ⟨m, hm⟩ := ho.add_one
        have h3 : finEvalInt 0 (cfDigit x) (t + 1) < x := by
          have h := finEvalInt_even_lt_infEvalInt (a₀ := 0) hd m
          rw [show 2 * m = t + 1 by omega] at h; rwa [← hx_eq] at h
        have h2 : medVal x t (r + 1) ≤ finEvalInt 0 (cfDigit x) (t + 1) := by
          rw [← medVal_last hx0 hx1 hirr ht]
          exact (medVal_strictMono_of_odd hx0 hx1 hirr ht ho).monotone (by omega)
        exact ⟨medVal_strictMono_of_odd hx0 hx1 hirr ht ho (Nat.lt_succ_self r),
          lt_of_le_of_lt h2 h3⟩
    · rw [qm_slope_symm]; exact (medVal_slope_upper hx0 hx1 hirr ht r).trans (le_max_left _ _)

private lemma qm_one_div_add_one_sub_piecewise {w : ℝ} (hw : 0 < w) :
    ∃ g h : ℝ,
      (1 - minkowskiQuestionMark (1 / (1 + w))) ≤ g ∧
      (1 - minkowskiQuestionMark (1 / (1 + w))) / w ≤ h ∧
      ((g = 1 / 2 ∧ h = 3 / 4) ∨ (g = 5 / 8 ∧ h = 5 / 8) ∨ (g = 3 / 4 ∧ h = 1 / 2) ∨
       (g = 7 / 8 ∧ h = 7 / 16) ∨ (g = 1 ∧ h = 1 / 3)) := by
  have hsym : 1 - minkowskiQuestionMark (1 / (1 + w)) = minkowskiQuestionMark (w / (1 + w)) := by
    rw [← show 1 - 1 / (1 + w) = w / (1 + w) by field_simp [(by linarith : 1 + w ≠ 0)]; ring,
      minkowskiQuestionMark_one_sub (by positivity)
        ((div_le_one (by linarith)).mpr (by linarith))]
  rw [hsym]; set z : ℝ := w / (1 + w)
  have hrat := minkowskiQuestionMark_rat_witness
  have h25 : minkowskiQuestionMark (2 / 5) = 3 / 8 := by
    have h := minkowskiQuestionMark_one_sub (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num)
    norm_num [hrat.2.2.2] at h; exact h
  have h34 : minkowskiQuestionMark (3 / 4) = 7 / 8 := by
    have h14 := minkowskiQuestionMark_inv_add_nat 3 (w := 0) le_rfl; norm_num at h14
    have h := minkowskiQuestionMark_one_sub (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    norm_num [h14] at h; exact h
  have hpiece : ∀ {a b g h : ℝ}, 0 < a → a < w → w ≤ b →
      minkowskiQuestionMark (b / (1 + b)) = g → g / a ≤ h →
      minkowskiQuestionMark z ≤ g ∧ minkowskiQuestionMark z / w ≤ h :=
      fun {a b g h} ha haw hwb hgb hga ↦ by
    have hz_le : z ≤ b / (1 + b) := by
      dsimp [z]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have h1 := (minkowskiQuestionMark_monotone hz_le).trans hgb.le
    have hga' := (div_le_iff₀ ha).mp hga
    have hh0 : 0 ≤ h := le_trans (div_nonneg (hgb ▸ (minkowskiQuestionMark_mem_Icc _).1) ha.le) hga
    exact ⟨h1, (div_le_iff₀ hw).mpr (by nlinarith)⟩
  by_cases hw1 : w ≤ 1
  · refine ⟨1 / 2, 3 / 4, ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
    · refine (minkowskiQuestionMark_monotone ?_).trans hrat.1.le
      dsimp [z]; rw [div_le_iff₀ (by linarith)]; linarith
    · by_cases hw13 : w ≤ 1 / 3
      · set n : ℕ := ⌊1 / w⌋₊
        have hn3 : 3 ≤ n := Nat.le_floor (by rw [le_div_iff₀ hw]; norm_num; linarith)
        have hwn : (n : ℝ) * w ≤ 1 := by
          have := Nat.floor_le (a := 1 / w) (by positivity); rw [le_div_iff₀ hw] at this; linarith
        have hn1 : 1 / ((n : ℝ) + 1) < w := by
          have h1 := Nat.lt_floor_add_one (1 / w); rw [div_lt_iff₀ hw] at h1
          exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
        have hmono : minkowskiQuestionMark z ≤ 1 / (2 : ℝ) ^ n := by
          have hz_le : z ≤ 1 / ((n : ℝ) + 1) := by
            dsimp [z]; rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
          exact (minkowskiQuestionMark_monotone hz_le).trans
            (by simpa using (minkowskiQuestionMark_inv_add_nat n (w := 0) le_rfl).le)
        have hnat : ∀ m : ℕ, 3 ≤ m → 4 * (m + 1) ≤ 3 * 2 ^ m := fun m hm ↦ by
          induction m, hm using Nat.le_induction with
          | base => decide | succ k _ ih => rw [pow_succ 2 k]; omega
        have hR : (4 : ℝ) * ((n : ℝ) + 1) ≤ 3 * (2 : ℝ) ^ n := by exact_mod_cast hnat n hn3
        calc
          minkowskiQuestionMark z / w ≤ (1 / (2 : ℝ) ^ n) / (1 / ((n : ℝ) + 1)) :=
            div_le_div₀ (by positivity) hmono (by positivity) hn1.le
          _ = ((n : ℝ) + 1) / (2 : ℝ) ^ n := by
            field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0), (by positivity : (n : ℝ) + 1 ≠ 0)]
          _ ≤ 3 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      · by_cases hw12 : w ≤ 1 / 2
        · exact (hpiece (a := 1 / 3) (b := 1 / 2) (g := 1 / 4) (h := 3 / 4) (by norm_num)
            (lt_of_not_ge hw13) hw12 (by norm_num [hrat.2.2.1]) (by norm_num)).2
        · by_cases hw23 : w ≤ 2 / 3
          · exact (hpiece (a := 1 / 2) (b := 2 / 3) (g := 3 / 8) (h := 3 / 4) (by norm_num)
              (lt_of_not_ge hw12) hw23 (by norm_num [h25]) (by norm_num)).2
          · exact (hpiece (a := 2 / 3) (b := 1) (g := 1 / 2) (h := 3 / 4) (by norm_num)
              (lt_of_not_ge hw23) hw1 (by norm_num [hrat.1]) (by norm_num)).2
  · by_cases hw32 : w ≤ 3 / 2
    · have ⟨h1, h2⟩ := hpiece (a := 1) (b := 3 / 2) (g := 5 / 8) (h := 5 / 8) (by norm_num)
        (lt_of_not_ge hw1) hw32 (by norm_num [hrat.2.2.2]) (by norm_num)
      exact ⟨5 / 8, 5 / 8, h1, h2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · by_cases hw2 : w ≤ 2
      · have ⟨h1, h2⟩ := hpiece (a := 3 / 2) (b := 2) (g := 3 / 4) (h := 1 / 2) (by norm_num)
          (lt_of_not_ge hw32) hw2 (by norm_num [hrat.2.1]) (by norm_num)
        exact ⟨3 / 4, 1 / 2, h1, h2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · by_cases hw3 : w ≤ 3
        · have ⟨h1, h2⟩ := hpiece (a := 2) (b := 3) (g := 7 / 8) (h := 7 / 16) (by norm_num)
            (lt_of_not_ge hw2) hw3 (by norm_num [h34]) (by norm_num)
          exact ⟨7 / 8, 7 / 16, h1, h2, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
        · have h1 : minkowskiQuestionMark z ≤ 1 := (minkowskiQuestionMark_mem_Icc _).2
          exact ⟨1, 1 / 3, h1, (div_le_iff₀ hw).mpr (by linarith [lt_of_not_ge hw3]),
            Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩

private lemma quadratic_med_ratio_bound {g h ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hgh : (g = 1 / 2 ∧ h = 3 / 4) ∨ (g = 5 / 8 ∧ h = 5 / 8) ∨ (g = 3 / 4 ∧ h = 1 / 2) ∨
           (g = 7 / 8 ∧ h = 7 / 16) ∨ (g = 1 ∧ h = 1 / 3))
    (r : ℕ) :
    g * ((r : ℝ) + 1 + ρ) * ((r : ℝ) + ρ) + h * ((r : ℝ) + 1 + ρ) ^ 2 ≤
      4 * (2 : ℝ) ^ r * max 1 (2 * ρ ^ 2) := by
  have ⟨hg_le1, hh_le34⟩ : g ≤ 1 ∧ h ≤ 3 / 4 := by
    rcases hgh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨by norm_num, by norm_num⟩
  rcases Nat.lt_or_ge r 4 with hr4 | hr4
  · have hcase : ∀ (lam : ℝ), 0 ≤ lam → lam ≤ 1 →
        g * ((r : ℝ) + 1 + ρ) * ((r : ℝ) + ρ) + h * ((r : ℝ) + 1 + ρ) ^ 2 ≤
          4 * (2 : ℝ) ^ r * ((1 - lam) + lam * (2 * ρ ^ 2)) →
        g * ((r : ℝ) + 1 + ρ) * ((r : ℝ) + ρ) + h * ((r : ℝ) + 1 + ρ) ^ 2 ≤
          4 * (2 : ℝ) ^ r * max 1 (2 * ρ ^ 2) := fun lam hlam0 hlam1 hle ↦ by
      refine hle.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      nlinarith [le_max_left (1 : ℝ) (2 * ρ ^ 2),
        mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) (2 * ρ ^ 2)) hlam0]
    interval_cases r
    · refine hcase (1 / 2) (by norm_num) (by norm_num) ?_
      rcases hgh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · nlinarith [sq_nonneg (11 * ρ - 8)]
      · nlinarith [sq_nonneg (22 * ρ - 15)]
      · nlinarith [sq_nonneg (11 * ρ - 7)]
      · nlinarith [sq_nonneg (43 * ρ - 28)]
      · nlinarith [sq_nonneg (8 * ρ - 5)]
    · refine hcase (1 / 3) (by norm_num) (by norm_num) ?_; push_cast
      rcases hgh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · nlinarith [sq_nonneg (49 * ρ - 27)]
      · nlinarith [sq_nonneg (98 * ρ - 53)]
      · nlinarith [sq_nonneg (49 * ρ - 26)]
      · nlinarith [sq_nonneg (193 * ρ - 105)]
      · nlinarith [sq_nonneg (48 * ρ - 26)]
    · refine hcase (1 / 4) (by norm_num) (by norm_num) ?_; push_cast
      rcases hgh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        nlinarith [sq_nonneg (ρ - 1)]
    · refine hcase (1 / 3) (by norm_num) (by norm_num) ?_; push_cast
      rcases hgh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        nlinarith [sq_nonneg (ρ - 1)]
  · have hnat : ∀ m : ℕ, 4 ≤ m → 7 * (m + 2) ^ 2 ≤ 16 * 2 ^ m := fun m hm ↦ by
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ k hk ih => rw [show k + 1 + 2 = k + 3 by omega, pow_succ 2 k]; nlinarith
    have hr_pow : 7 * ((r : ℝ) + 2) ^ 2 ≤ 16 * (2 : ℝ) ^ r := by exact_mod_cast hnat r hr4
    have hA : g * ((r : ℝ) + 1 + ρ) * ((r : ℝ) + ρ) ≤ 1 * ((r : ℝ) + 2) ^ 2 := by
      have : 0 ≤ ((r : ℝ) + 1 + ρ) * ((r : ℝ) + ρ) := by positivity
      nlinarith [mul_le_mul (by linarith : (r : ℝ) + 1 + ρ ≤ (r : ℝ) + 2)
        (by linarith : (r : ℝ) + ρ ≤ (r : ℝ) + 2) (by positivity) (by positivity)]
    have hB : h * ((r : ℝ) + 1 + ρ) ^ 2 ≤ (3 / 4 : ℝ) * ((r : ℝ) + 2) ^ 2 := by
      have : ((r : ℝ) + 1 + ρ) ^ 2 ≤ ((r : ℝ) + 2) ^ 2 := by nlinarith
      nlinarith
    nlinarith [le_max_left (1 : ℝ) (2 * ρ ^ 2), show (0 : ℝ) ≤ 4 * (2 : ℝ) ^ r by positivity]

private lemma mobiusVal_slope_upper {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hirr : Irrational x) {t : ℕ} (ht : 2 ≤ t) (r : ℕ) {w : ℝ} (hw : 0 < w) :
    (minkowskiQuestionMark (medVal x t (r + 1)) - minkowskiQuestionMark (mobiusVal x t r w)) /
        (medVal x t (r + 1) - mobiusVal x t r w) ≤
      max (4 * (cfDenSeq (cfDigit x) t : ℝ) ^ 2 / (2 : ℝ) ^ (partialQuotSum x t))
          (4 * (cfDenSeq (cfDigit x) (t - 1) : ℝ) ^ 2 /
            (2 : ℝ) ^ (partialQuotSum x (t - 1))) := by
  have hd : ∀ i, 1 ≤ i → 1 ≤ cfDigit x i := fun _ hi ↦ cfDigit_pos_of_irrational hx0 hx1 hirr hi
  have ht1 : 1 ≤ t := by omega
  set qt : ℝ := (cfDenSeq (cfDigit x) t : ℝ)
  set qp : ℝ := (cfDenSeq (cfDigit x) (t - 1) : ℝ)
  set Q0 : ℝ := (medDen x t r : ℝ)
  set Q1 : ℝ := (medDen x t (r + 1) : ℝ)
  have hqt : 0 < qt := Nat.cast_pos.mpr (cfDenSeq_pos fun _ hj _ ↦ hd _ hj)
  have hQ0 : 0 < Q0 := Nat.cast_pos.mpr (medDen_pos hx0 hx1 hirr t r)
  have hQ1 : 0 < Q1 := Nat.cast_pos.mpr (medDen_pos hx0 hx1 hirr t (r + 1))
  have hne : medVal x t (r + 1) ≠ mobiusVal x t r w := by
    intro h
    have hsub := medVal_succ_sub_mobiusVal hx0 hx1 hirr ht1 r hw.le
    rw [h, sub_self] at hsub
    have hD : 0 < Q1 * (w * Q0 + Q1) := by positivity
    rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hsub.symm).resolve_right hD.ne') with hpow | hw0
    · exact pow_ne_zero (t + 1) (by norm_num : (-1 : ℝ) ≠ 0) hpow
    · linarith
  rw [qm_slope_eq_abs_div hne.symm,
    abs_minkowskiQuestionMark_medVal_succ_sub_mobiusVal hx0 hx1 hirr ht1 r hw.le,
    abs_medVal_succ_sub_mobiusVal hx0 hx1 hirr ht1 r hw.le]
  set g_qm : ℝ := 1 - minkowskiQuestionMark (1 / (1 + w))
  have hslope_eq : (g_qm / (2 : ℝ) ^ (partialQuotSum x t + r)) / (w / (Q1 * (w * Q0 + Q1))) =
      (g_qm * (Q1 * Q0) + (g_qm / w) * Q1 ^ 2) / (2 : ℝ) ^ (partialQuotSum x t + r) := by
    field_simp [hw.ne', (by positivity : (2 : ℝ) ^ (partialQuotSum x t + r) ≠ 0),
      hQ0.ne', hQ1.ne', (by positivity : w * Q0 + Q1 ≠ 0)]
  rw [hslope_eq]
  obtain ⟨g, h, hg_bd, hh_bd, hgh⟩ := qm_one_div_add_one_sub_piecewise hw
  set ρ : ℝ := qp / qt
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := (div_le_one hqt).mpr (by
    dsimp [qp, qt]; exact_mod_cast cfDenSeq_mono (fun _ hj _ ↦ hd _ hj) (by omega))
  have hQr_eq : Q0 = ((r : ℝ) + ρ) * qt := by
    rw [add_mul, show ρ * qt = qp from div_mul_cancel₀ _ hqt.ne']
    dsimp [Q0, qt, qp]; rw [medDen_def]; push_cast; ring
  have hQr1_eq : Q1 = ((r : ℝ) + 1 + ρ) * qt := by
    rw [add_mul, show ρ * qt = qp from div_mul_cancel₀ _ hqt.ne']
    dsimp [Q1, qt, qp]; rw [medDen_def]; push_cast; ring
  have hmax_rel :
      4 * qt ^ 2 / (2 : ℝ) ^ partialQuotSum x t * max 1 (2 * ρ ^ 2) ≤
      max (4 * qt ^ 2 / (2 : ℝ) ^ partialQuotSum x t)
          (4 * qp ^ 2 / (2 : ℝ) ^ partialQuotSum x (t - 1)) := by
    rcases max_choice (1 : ℝ) (2 * ρ ^ 2) with hmax1 | hmax2
    · rw [hmax1, mul_one]; exact le_max_left _ _
    · rw [hmax2]; refine le_trans ?_ (le_max_right _ _)
      have hSt : partialQuotSum x t = partialQuotSum x (t - 1) + cfDigit x t := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht1
        rw [Nat.add_sub_cancel, partialQuotSum_succ]
      have h2a : (2 : ℝ) ≤ (2 : ℝ) ^ cfDigit x t := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hd t ht1)
      have hden_eq : qt ^ 2 * ρ ^ 2 = qp ^ 2 := by dsimp [ρ]; field_simp [hqt.ne']
      rw [hSt, pow_add]
      calc
        4 * qt ^ 2 / ((2 : ℝ) ^ partialQuotSum x (t - 1) * (2 : ℝ) ^ cfDigit x t) * (2 * ρ ^ 2)
          = (8 * qp ^ 2) / ((2 : ℝ) ^ partialQuotSum x (t - 1) * (2 : ℝ) ^ cfDigit x t) := by
            rw [← hden_eq]; ring
        _ ≤ (8 * qp ^ 2) / ((2 : ℝ) ^ partialQuotSum x (t - 1) * 2) := by gcongr
        _ = 4 * qp ^ 2 / (2 : ℝ) ^ partialQuotSum x (t - 1) := by ring
  have hnum_le : g_qm * (Q1 * Q0) + (g_qm / w) * Q1 ^ 2 ≤
      (g * ((r : ℝ) + 1 + ρ) * ((r : ℝ) + ρ) + h * ((r : ℝ) + 1 + ρ) ^ 2) * qt ^ 2 := by
    calc
      g_qm * (Q1 * Q0) + (g_qm / w) * Q1 ^ 2
        ≤ g * (Q1 * Q0) + h * Q1 ^ 2 := add_le_add (by gcongr) (by gcongr)
      _ = (g * ((r : ℝ) + 1 + ρ) * ((r : ℝ) + ρ) + h * ((r : ℝ) + 1 + ρ) ^ 2) * qt ^ 2 := by
          rw [hQr_eq, hQr1_eq]; ring
  have hquad := quadratic_med_ratio_bound hρ0 hρ1 hgh r
  calc
    (g_qm * (Q1 * Q0) + (g_qm / w) * Q1 ^ 2) / (2 : ℝ) ^ (partialQuotSum x t + r)
      ≤ ((g * ((r : ℝ) + 1 + ρ) * ((r : ℝ) + ρ) + h * ((r : ℝ) + 1 + ρ) ^ 2) * qt ^ 2) /
          ((2 : ℝ) ^ partialQuotSum x t * (2 : ℝ) ^ r) := by rw [pow_add]; gcongr
    _ ≤ ((4 * (2 : ℝ) ^ r * max 1 (2 * ρ ^ 2)) * qt ^ 2) /
          ((2 : ℝ) ^ partialQuotSum x t * (2 : ℝ) ^ r) := by gcongr
    _ = 4 * qt ^ 2 / (2 : ℝ) ^ partialQuotSum x t * max 1 (2 * ρ ^ 2) := by
        field_simp [(by positivity : (2 : ℝ) ^ r ≠ 0)]
    _ ≤ max (4 * qt ^ 2 / (2 : ℝ) ^ partialQuotSum x t)
            (4 * qp ^ 2 / (2 : ℝ) ^ partialQuotSum x (t - 1)) := hmax_rel

/-! ### Lemma 3.2: Upper Increment Bound -/

/-- **Lemma 3.2** (strong form with arbitrary threshold `T`, `\label{derlemup}` /
`\label{derlemupeq}`): for irrational `x ∈ (0, 1)` and every `T : ℕ`, there exists `η > 0` such
that for all `δ ≠ 0` with `|δ| < η`, there exists `t ≥ T` satisfying
`(?(x + δ) - ?(x)) / δ ≤ ⟨A_t⟩^2 / 2^{S_x(t) - 2}`. -/
theorem lemma_derlemup_strong {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x)
    (T : ℕ) :
    ∃ η > 0, ∀ δ : ℝ, δ ≠ 0 → |δ| < η →
      ∃ t : ℕ, T ≤ t ∧
        (minkowskiQuestionMark (x + δ) - minkowskiQuestionMark x) / δ ≤
          ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) ^ 2 /
            (2 : ℝ) ^ ((partialQuotSum x t : ℤ) - 2) := by
  obtain ⟨η, hη, hbr⟩ := exists_mediant_or_convergent_bracket hx0 hx1 hirr T
  refine ⟨η, hη, fun δ hδ hlt ↦ ?_⟩
  obtain ⟨t, ht_ge, hcase⟩ := hbr δ hδ hlt
  have ht2 : 2 ≤ t := by omega
  have ht1 : 1 ≤ t := by omega
  rw [show (minkowskiQuestionMark (x + δ) - minkowskiQuestionMark x) / δ =
      (minkowskiQuestionMark (x + δ) - minkowskiQuestionMark x) / ((x + δ) - x) by ring_nf]
  have hgoal_fmt : ∀ s : ℕ, T ≤ s →
      (minkowskiQuestionMark (x + δ) - minkowskiQuestionMark x) / ((x + δ) - x) ≤
        4 * (cfDenSeq (cfDigit x) s : ℝ) ^ 2 / (2 : ℝ) ^ (partialQuotSum x s) →
      ∃ u : ℕ, T ≤ u ∧
        (minkowskiQuestionMark (x + δ) - minkowskiQuestionMark x) / ((x + δ) - x) ≤
          ((GenContFract.continuant (cfPrefix x u) : ℕ) : ℝ) ^ 2 /
            (2 : ℝ) ^ ((partialQuotSum x u : ℤ) - 2) := fun s hs hle ↦
    ⟨s, hs, by rwa [continuant_cfPrefix, two_pow_zpow_sub_two, div_div_eq_mul_div, mul_comm _ 4]⟩
  rcases hcase with heq | ⟨r, hr, hord⟩
  · exact hgoal_fmt (t + 1) (by omega)
      (by rw [heq]; exact convergent_slope_upper hx0 hx1 hirr (by omega))
  · set M3 : ℝ :=
      max (max (4 * (cfDenSeq (cfDigit x) (t - 1) : ℝ) ^ 2 / (2 : ℝ) ^ partialQuotSum x (t - 1))
               (4 * (cfDenSeq (cfDigit x) t : ℝ) ^ 2 / (2 : ℝ) ^ partialQuotSum x t))
          (4 * (cfDenSeq (cfDigit x) (t + 1) : ℝ) ^ 2 / (2 : ℝ) ^ partialQuotSum x (t + 1))
    set k : ℕ := cfDigit x (t + 1) - (r + 1)
    have hxm := slope_x_medVal_upper hx0 hx1 hirr ht1 k (by omega)
    rw [show cfDigit x (t + 1) - k = r + 1 by omega] at hxm
    have hxm3 : (minkowskiQuestionMark (medVal x t (r + 1)) - minkowskiQuestionMark x) /
        (medVal x t (r + 1) - x) ≤ M3 :=
      hxm.trans (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
    have hmid : (minkowskiQuestionMark (x + δ) - minkowskiQuestionMark (medVal x t (r + 1))) /
        ((x + δ) - medVal x t (r + 1)) ≤ M3 := by
      by_cases hy_eq : x + δ = medVal x t r
      · rw [hy_eq, qm_slope_symm]
        exact (medVal_slope_upper hx0 hx1 hirr ht1 r).trans
          (le_trans (le_max_right _ _) (le_max_left _ _))
      · have hstrict : (medVal x t r < x + δ ∧ x + δ < medVal x t (r + 1)) ∨
            (medVal x t (r + 1) < x + δ ∧ x + δ < medVal x t r) := by
          rcases hord with ⟨_, h1, h2, _, _, _⟩ | ⟨_, _, _, _, h4, h5⟩
          · exact Or.inl ⟨lt_of_le_of_ne h1 (Ne.symm hy_eq), h2⟩
          · exact Or.inr ⟨h4, lt_of_le_of_ne h5 hy_eq⟩
        obtain ⟨w, hw, hMw⟩ := exists_mobiusVal_eq hx0 hx1 hirr t hstrict
        have hmob := mobiusVal_slope_upper hx0 hx1 hirr ht2 r hw
        rw [hMw, qm_slope_symm] at hmob
        exact hmob.trans (le_trans (max_le (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
    have hbound : (minkowskiQuestionMark (x + δ) - minkowskiQuestionMark x) / ((x + δ) - x) ≤ M3 :=
      mediant_chord_le (v := medVal x t (r + 1))
        (by rcases hord with ⟨_, _, h2, h3, h4, _⟩ | ⟨_, _, h2, h3, h4, _⟩
            · exact Or.inr ⟨h2, lt_of_le_of_lt h3 h4⟩
            · exact Or.inl ⟨lt_of_lt_of_le h2 h3, h4⟩) hxm3 hmid
    rcases le_max_iff.mp hbound with h12 | h3
    · rcases le_max_iff.mp h12 with h_prev | h_cur
      · exact hgoal_fmt (t - 1) (by omega) h_prev
      · exact hgoal_fmt t (by omega) h_cur
    · exact hgoal_fmt (t + 1) (by omega) h3

/-- **Lemma 3.2** (`\label{derlemup}` / `\label{derlemupeq}`): for irrational `x ∈ (0, 1)` and
sufficiently small `δ ≠ 0`, there exists `t ≥ 1` such that
`(?(x + δ) - ?(x)) / δ ≤ ⟨A_t⟩^2 / 2^{S_x(t) - 2}`. -/
theorem lemma_derlemup {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x) :
    ∃ η > 0, ∀ δ : ℝ, δ ≠ 0 → |δ| < η →
      ∃ t : ℕ, 1 ≤ t ∧
        (minkowskiQuestionMark (x + δ) - minkowskiQuestionMark x) / δ ≤
          ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) ^ 2 /
            (2 : ℝ) ^ ((partialQuotSum x t : ℤ) - 2) :=
  lemma_derlemup_strong hx0 hx1 hirr 1

/-! ### Lemma 3.1: Lower Increment Bound -/

private lemma medDen_last {x : ℝ} {t : ℕ} (ht : 1 ≤ t) :
    medDen x t (cfDigit x (t + 1)) = cfDenSeq (cfDigit x) (t + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [medDen_def, Nat.add_sub_cancel, cfDenSeq_add_two]

private lemma mul_two_pow_ge_add_one {r a : ℕ} (hr : 1 ≤ r) (hra : r ≤ a) :
    a + 1 ≤ r * 2 ^ (a - r + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hra
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => omega
  | succ k ih => have := ih (by omega); rw [pow_succ 2 (k + 1)]; nlinarith

private lemma lower_mobius_last_step {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hirr : Irrational x) {t r : ℕ} (ht : 1 ≤ t) (heq_a : r + 1 = cfDigit x (t + 1))
    {w : ℝ} (hw : 0 < w) (hw_lt1 : w < 1) (hMw : mobiusVal x t r w = y) (hxy_ne : x ≠ y)
    (hqm_split :
      |minkowskiQuestionMark (medVal x t (r + 1)) - minkowskiQuestionMark y| ≤
        |minkowskiQuestionMark y - minkowskiQuestionMark x| ∧
      |minkowskiQuestionMark (finEvalInt 0 (cfDigit x) (t + 1)) - minkowskiQuestionMark x| ≤
        |minkowskiQuestionMark y - minkowskiQuestionMark x|)
    (hdx_split : |y - x| =
      |medVal x t (r + 1) - y| + |finEvalInt 0 (cfDigit x) (t + 1) - x|) :
    (cfDenSeq (cfDigit x) (t + 2) : ℝ) * (cfDenSeq (cfDigit x) (t + 1) : ℝ) /
        (2 : ℝ) ^ (partialQuotSum x (t + 2) + 4) ≤
      |minkowskiQuestionMark y - minkowskiQuestionMark x| / |y - x| := by
  have hd : ∀ i, 1 ≤ i → 1 ≤ cfDigit x i := fun _ hi ↦ cfDigit_pos_of_irrational hx0 hx1 hirr hi
  have hx_eq := eq_infEvalInt_of_irrational hx0 hx1 hirr
  set q1 : ℝ := (cfDenSeq (cfDigit x) (t + 1) : ℝ)
  set q2 : ℝ := (cfDenSeq (cfDigit x) (t + 2) : ℝ)
  set S1 : ℕ := partialQuotSum x (t + 1)
  set S2 : ℕ := partialQuotSum x (t + 2)
  have hdx_pos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hxy_ne.symm)
  have hQr_pos : (0 : ℝ) < medDen x t r := Nat.cast_pos.mpr (medDen_pos hx0 hx1 hirr t r)
  have hqt1_pos : 0 < q1 := Nat.cast_pos.mpr (cfDenSeq_pos fun _ hj _ ↦ hd _ hj)
  have hqt2_pos : 0 < q2 := Nat.cast_pos.mpr (cfDenSeq_pos fun _ hj _ ↦ hd _ hj)
  have hQ_last : medDen x t (r + 1) = cfDenSeq (cfDigit x) (t + 1) := by
    rw [heq_a, medDen_last ht]
  have hcx_lt : |finEvalInt 0 (cfDigit x) (t + 1) - x| < 1 / (q1 * q2) := by
    have h := abs_infEvalInt_sub_finEvalInt_lt (a₀ := 0) hd (t + 1)
    rwa [← hx_eq, abs_sub_comm] at h
  have hmy_le : |medVal x t (r + 1) - y| ≤ w / q1 ^ 2 := by
    rw [← hMw, abs_medVal_succ_sub_mobiusVal hx0 hx1 hirr ht r hw.le, hQ_last, sq]
    gcongr; linarith [mul_pos hw hQr_pos]
  have ha2_pos : (0 : ℝ) < cfDigit x (t + 2) := Nat.cast_pos.mpr (hd (t + 2) (by omega))
  have hq2_le : q2 ≤ ((cfDigit x (t + 2) : ℝ) + 1) * q1 := by
    dsimp [q1, q2]; exact_mod_cast cfDenSeq_succ_le hx0 hx1 hirr (by omega : 1 ≤ t + 1)
  by_cases hwa : w ≤ 1 / (cfDigit x (t + 2) : ℝ)
  · have hqm_cx := (minkowskiQuestionMark_sub_finEvalInt_bounds hx0 hx1 hirr (t + 1)).1
    rw [abs_sub_comm, ← partialQuotSum_def] at hqm_cx
    have hqm_lo : 1 / (2 : ℝ) ^ S2 ≤ |minkowskiQuestionMark y - minkowskiQuestionMark x| :=
      hqm_cx.le.trans hqm_split.2
    have hq2_le2 : q2 ≤ 2 * (cfDigit x (t + 2) : ℝ) * q1 := by
      have : (1 : ℝ) ≤ cfDigit x (t + 2) := by exact_mod_cast hd (t + 2) (by omega)
      nlinarith
    have hmy_le2 : |medVal x t (r + 1) - y| ≤ 2 / (q1 * q2) := by
      refine hmy_le.trans ?_; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hw_mul : w * (cfDigit x (t + 2) : ℝ) ≤ 1 := (le_div_iff₀ ha2_pos).mp hwa
      have h1 : w * (q1 * q2) ≤ w * (q1 * (2 * (cfDigit x (t + 2) : ℝ) * q1)) := by gcongr
      nlinarith [sq_nonneg q1]
    have hdx_hi : |y - x| ≤ 16 / (q1 * q2) := by
      have : 2 / (q1 * q2) + 1 / (q1 * q2) ≤ 16 / (q1 * q2) := by rw [← add_div]; gcongr; norm_num
      linarith [hdx_split, hmy_le2, hcx_lt]
    calc
      q2 * q1 / (2 : ℝ) ^ (S2 + 4) = (1 / (2 : ℝ) ^ S2) / (16 / (q1 * q2)) := by
          rw [pow_add]; norm_num
          field_simp [hqt1_pos.ne', hqt2_pos.ne', (by positivity : (2 : ℝ) ^ S2 ≠ 0)]
      _ ≤ |minkowskiQuestionMark y - minkowskiQuestionMark x| / |y - x| :=
          div_le_div₀ (by positivity) hqm_lo hdx_pos hdx_hi
  · have hwa' : 1 / (cfDigit x (t + 2) : ℝ) < w := lt_of_not_ge hwa
    set j : ℕ := ⌊1 / w⌋₊
    have hj1 : 1 ≤ j := Nat.le_floor (by simpa using (one_le_div hw).mpr hw_lt1.le)
    have hj_lt : j < cfDigit x (t + 2) := (Nat.floor_lt (by positivity)).mpr
      ((div_lt_iff₀ hw).mpr (by linarith [(div_lt_iff₀ ha2_pos).mp hwa']))
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    have hw_le_j : w ≤ 1 / (j : ℝ) := by
      have hfl := Nat.floor_le (a := 1 / w) (by positivity)
      rw [le_div_iff₀ hw] at hfl; exact (le_div_iff₀ hj_pos).mpr (by linarith)
    have hj_lt_w : 1 / ((j : ℝ) + 1) < w := by
      have hfl := Nat.lt_floor_add_one (1 / w)
      rw [div_lt_iff₀ hw] at hfl; exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have hqm_w : 1 / (2 : ℝ) ^ (j + 1) ≤ 1 - minkowskiQuestionMark (1 / (1 + w)) := by
      have hsub1 : 1 - minkowskiQuestionMark (1 / (1 + w)) =
          minkowskiQuestionMark (w / (1 + w)) := by
        rw [← minkowskiQuestionMark_one_sub (by positivity)
            ((div_le_one (by linarith)).mpr (by linarith))]
        congr 1; field_simp [(by linarith : 1 + w ≠ 0)]; ring
      rw [hsub1]
      have hinv := minkowskiQuestionMark_inv_add_nat (j + 1) (w := 0) le_rfl
      simp only [Nat.cast_add, Nat.cast_one, add_zero, div_one, minkowskiQuestionMark_one] at hinv
      rw [show (j : ℝ) + 1 + 1 = (j : ℝ) + 2 by ring] at hinv
      rw [← hinv]; refine minkowskiQuestionMark_monotone ?_
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      linarith [(div_lt_iff₀ (by positivity)).mp hj_lt_w]
    have hqm_lo :
        1 / (2 : ℝ) ^ (S1 + j) ≤ |minkowskiQuestionMark y - minkowskiQuestionMark x| := by
      refine le_trans ?_ hqm_split.1
      rw [← hMw, abs_minkowskiQuestionMark_medVal_succ_sub_mobiusVal hx0 hx1 hirr ht r hw.le]
      have hS_eq : S1 + j = (partialQuotSum x t + r) + (j + 1) := by
        dsimp [S1]; rw [partialQuotSum_succ, ← heq_a]; omega
      rw [hS_eq, pow_add, show 1 / ((2 : ℝ) ^ (partialQuotSum x t + r) * (2 : ℝ) ^ (j + 1)) =
        (1 / (2 : ℝ) ^ (j + 1)) / (2 : ℝ) ^ (partialQuotSum x t + r) by ring]
      gcongr
    have hq2_ge : (j : ℝ) * q1 ≤ q2 := by
      have : j * cfDenSeq (cfDigit x) (t + 1) ≤ cfDenSeq (cfDigit x) (t + 2) := by
        rw [cfDenSeq_add_two]
        exact (Nat.mul_le_mul_right _ hj_lt.le).trans (Nat.le_add_right _ _)
      dsimp [q1, q2]; exact_mod_cast this
    have hdx_hi : |y - x| ≤ 2 / ((j : ℝ) * q1 ^ 2) := by
      have h1 : |medVal x t (r + 1) - y| ≤ 1 / ((j : ℝ) * q1 ^ 2) := by
        refine hmy_le.trans ?_; rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [(le_div_iff₀ hj_pos).mp hw_le_j, sq_nonneg q1]
      have h2 : |finEvalInt 0 (cfDigit x) (t + 1) - x| ≤ 1 / ((j : ℝ) * q1 ^ 2) := by
        refine hcx_lt.le.trans ?_
        rw [sq, show (j : ℝ) * (q1 * q1) = q1 * ((j : ℝ) * q1) by ring]; gcongr
      rw [hdx_split, show (2 : ℝ) / ((j : ℝ) * q1 ^ 2) =
        1 / ((j : ℝ) * q1 ^ 2) + 1 / ((j : ℝ) * q1 ^ 2) by ring]
      linarith
    have hpowR : (cfDigit x (t + 2) : ℝ) + 1 ≤
        (j : ℝ) * (2 : ℝ) ^ (cfDigit x (t + 2) - j + 3) := by
      exact_mod_cast (mul_two_pow_ge_add_one hj1 hj_lt.le).trans
        (Nat.mul_le_mul_left j (Nat.pow_le_pow_right (by omega) (by omega)))
    calc
      q2 * q1 / (2 : ℝ) ^ (S2 + 4) ≤ ((j : ℝ) * q1 ^ 2) / (2 : ℝ) ^ (S1 + j + 1) := by
          have hS2 : S2 = S1 + cfDigit x (t + 2) := partialQuotSum_succ x (t + 1)
          rw [show S2 + 4 = (S1 + j + 1) + (cfDigit x (t + 2) - j + 3) by omega,
            pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : q2 ≤ ((j : ℝ) * (2 : ℝ) ^ (cfDigit x (t + 2) - j + 3)) * q1 :=
            hq2_le.trans (mul_le_mul_of_nonneg_right hpowR hqt1_pos.le)
          have hSpos : (0 : ℝ) < (2 : ℝ) ^ (S1 + j + 1) := by positivity
          nlinarith [mul_le_mul_of_nonneg_right h1 hqt1_pos.le]
      _ = (1 / (2 : ℝ) ^ (S1 + j)) / (2 / ((j : ℝ) * q1 ^ 2)) := by
          rw [pow_succ 2]
          field_simp [hj_pos.ne', hqt1_pos.ne', (by positivity : (2 : ℝ) ^ (S1 + j) ≠ 0)]
      _ ≤ |minkowskiQuestionMark y - minkowskiQuestionMark x| / |y - x| :=
          div_le_div₀ (by positivity) hqm_lo hdx_pos hdx_hi

/-- **Lemma 3.1** (strong form with arbitrary threshold `T`, `\label{derlemlow}` /
`\label{derlemloweq}`): for irrational `x ∈ (0, 1)` and every `T : ℕ`, there exists `η > 0` such
that for all `δ ≠ 0` with `|δ| < η`, there exists `t ≥ max 1 T` satisfying
`⟨A_t⟩ ⟨A_{t-1}⟩ / 2^{S_x(t) + 4} ≤ (?(x + δ) - ?(x)) / δ`. -/
theorem lemma_derlemlow_strong {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x)
    (T : ℕ) :
    ∃ η > 0, ∀ δ : ℝ, δ ≠ 0 → |δ| < η →
      ∃ t : ℕ, max 1 T ≤ t ∧
        ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) *
          ((GenContFract.continuant (cfPrefix x (t - 1)) : ℕ) : ℝ) /
          (2 : ℝ) ^ (partialQuotSum x t + 4) ≤
        (minkowskiQuestionMark (x + δ) - minkowskiQuestionMark x) / δ := by
  have hd : ∀ i, 1 ≤ i → 1 ≤ cfDigit x i := fun _ hi ↦ cfDigit_pos_of_irrational hx0 hx1 hirr hi
  obtain ⟨η, hη, hbr⟩ := exists_mediant_or_convergent_bracket hx0 hx1 hirr T
  refine ⟨η, hη, fun δ hδ hlt ↦ ?_⟩
  obtain ⟨t, ht_ge, hcase⟩ := hbr δ hδ hlt
  have ht1 : 1 ≤ t := by omega
  have hxy_ne : x ≠ x + δ := fun h ↦ hδ (by linarith)
  have hxy_abs : (minkowskiQuestionMark (x + δ) - minkowskiQuestionMark x) / δ =
      |minkowskiQuestionMark (x + δ) - minkowskiQuestionMark x| / |(x + δ) - x| := by
    rw [← qm_slope_eq_abs_div hxy_ne, add_sub_cancel_left]
  have hdx_pos : 0 < |(x + δ) - x| := abs_pos.mpr (by simpa using hδ)
  set Goal : Prop := ∃ u : ℕ, max 1 T ≤ u ∧
    ((GenContFract.continuant (cfPrefix x u) : ℕ) : ℝ) *
      ((GenContFract.continuant (cfPrefix x (u - 1)) : ℕ) : ℝ) /
      (2 : ℝ) ^ (partialQuotSum x u + 4) ≤
    (minkowskiQuestionMark (x + δ) - minkowskiQuestionMark x) / δ
  have hgoal_fmt : ∀ s : ℕ, max 1 T ≤ s →
      (cfDenSeq (cfDigit x) s : ℝ) * (cfDenSeq (cfDigit x) (s - 1) : ℝ) /
          (2 : ℝ) ^ (partialQuotSum x s + 4) ≤
        (minkowskiQuestionMark (x + δ) - minkowskiQuestionMark x) / δ → Goal := fun s hs hle ↦
    ⟨s, hs, by rwa [continuant_cfPrefix, continuant_cfPrefix]⟩
  rcases hcase with heq | ⟨r, hr, hord⟩
  · refine hgoal_fmt (t + 2) (by omega) ?_
    have hlow := convergent_slope_lower hx0 hx1 hirr (t + 1)
    rw [hxy_abs, heq, ← qm_slope_eq_abs_div (convergent_ne hx0 hx1 hirr (t + 1)),
      show t + 2 - 1 = t + 1 by omega]
    exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_right _ 4))) hlow.le
  · set qt : ℝ := (cfDenSeq (cfDigit x) t : ℝ)
    set Qr : ℝ := (medDen x t r : ℝ)
    have hqt_pos : 0 < qt := Nat.cast_pos.mpr (cfDenSeq_pos fun _ hj _ ↦ hd _ hj)
    have hQr_pos : 0 < Qr := Nat.cast_pos.mpr (medDen_pos hx0 hx1 hirr t r)
    have hdx_le_med : |(x + δ) - x| ≤ 1 / (qt * Qr) := by
      rw [← abs_finEvalInt_sub_medVal hx0 hx1 hirr ht1 r]
      rcases hord with ⟨_, h1, h2, h3, h4, h5⟩ | ⟨_, h1, h2, h3, h4, h5⟩
      · rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]; linarith
    have hfrom_lower : 1 / (2 : ℝ) ^ (partialQuotSum x t + r + 1) ≤
        |minkowskiQuestionMark (x + δ) - minkowskiQuestionMark x| → Goal := fun hqm_lo ↦ by
      have hrat : qt * Qr / (2 : ℝ) ^ (partialQuotSum x t + r + 1) ≤
          (minkowskiQuestionMark (x + δ) - minkowskiQuestionMark x) / δ := by
        rw [hxy_abs]
        calc
          qt * Qr / (2 : ℝ) ^ (partialQuotSum x t + r + 1)
            = (1 / (2 : ℝ) ^ (partialQuotSum x t + r + 1)) / (1 / (qt * Qr)) := by
              field_simp [hqt_pos.ne', hQr_pos.ne',
                (by positivity : (2 : ℝ) ^ (partialQuotSum x t + r + 1) ≠ 0)]
          _ ≤ |minkowskiQuestionMark (x + δ) - minkowskiQuestionMark x| / |(x + δ) - x| :=
              div_le_div₀ (by positivity) hqm_lo hdx_pos hdx_le_med
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · refine hgoal_fmt t (by omega) (le_trans ?_ hrat)
        have hQ0 : Qr = (cfDenSeq (cfDigit x) (t - 1) : ℝ) := by dsimp [Qr]; rw [medDen_def]; simp
        rw [hQ0]; exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
      · refine hgoal_fmt (t + 1) (by omega) (le_trans ?_ hrat)
        rw [show t + 1 - 1 = t by omega,
          show partialQuotSum x (t + 1) + 4 =
            (partialQuotSum x t + r + 1) + (cfDigit x (t + 1) - r + 3) by
            rw [partialQuotSum_succ]; omega,
          pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
        have hq_rec : (cfDenSeq (cfDigit x) (t + 1) : ℝ) ≤
            ((cfDigit x (t + 1) : ℝ) + 1) * qt := by
          dsimp [qt]; exact_mod_cast cfDenSeq_succ_le hx0 hx1 hirr ht1
        have hQr_ge : (r : ℝ) * qt ≤ Qr := by
          dsimp [Qr]; rw [medDen_def]; push_cast
          linarith [Nat.cast_nonneg (α := ℝ) (cfDenSeq (cfDigit x) (t - 1))]
        have hpowR : (cfDigit x (t + 1) : ℝ) + 1 ≤
            (r : ℝ) * (2 : ℝ) ^ (cfDigit x (t + 1) - r + 3) := by
          exact_mod_cast (mul_two_pow_ge_add_one hrpos (by omega)).trans
            (Nat.mul_le_mul_left r (Nat.pow_le_pow_right (by omega) (by omega)))
        have hmain : (cfDenSeq (cfDigit x) (t + 1) : ℝ) ≤
            Qr * (2 : ℝ) ^ (cfDigit x (t + 1) - r + 3) := by
          calc
            (cfDenSeq (cfDigit x) (t + 1) : ℝ) ≤ ((cfDigit x (t + 1) : ℝ) + 1) * qt := hq_rec
            _ ≤ ((r : ℝ) * (2 : ℝ) ^ (cfDigit x (t + 1) - r + 3)) * qt := by gcongr
            _ = ((r : ℝ) * qt) * (2 : ℝ) ^ (cfDigit x (t + 1) - r + 3) := by ring
            _ ≤ Qr * (2 : ℝ) ^ (cfDigit x (t + 1) - r + 3) := by gcongr
        have hSpos : (0 : ℝ) < (2 : ℝ) ^ (partialQuotSum x t + r + 1) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hmain hqt_pos.le]
    rcases lt_or_eq_of_le hr with hlt_a | heq_a
    · refine hfrom_lower ?_
      rw [add_assoc, ← abs_minkowskiQuestionMark_medVal_succ_sub hx0 hx1 hirr ht1 (r + 1)]
      rcases hord with ⟨ho, _, h2, _, h4, _⟩ | ⟨he, _, h2, _, h4, _⟩
      · have hm12 := medVal_strictMono_of_odd hx0 hx1 hirr ht1 ho (Nat.lt_succ_self (r + 1))
        have hm2_le : medVal x t (r + 2) ≤ finEvalInt 0 (cfDigit x) (t + 1) := by
          rw [← medVal_last hx0 hx1 hirr ht1]
          exact (medVal_strictMono_of_odd hx0 hx1 hirr ht1 ho).monotone (by omega)
        have := minkowskiQuestionMark_monotone h2.le
        have hq2 := minkowskiQuestionMark_monotone hm12.le
        have := minkowskiQuestionMark_monotone (le_trans hm2_le h4.le)
        rw [abs_of_nonneg (sub_nonneg.mpr hq2), abs_of_nonpos (sub_nonpos.mpr (by linarith))]
        linarith
      · have hm12 := medVal_strictAnti_of_even hx0 hx1 hirr ht1 he (Nat.lt_succ_self (r + 1))
        have hm2_ge : finEvalInt 0 (cfDigit x) (t + 1) ≤ medVal x t (r + 2) := by
          rw [← medVal_last hx0 hx1 hirr ht1]
          exact (medVal_strictAnti_of_even hx0 hx1 hirr ht1 he).antitone (by omega)
        have := minkowskiQuestionMark_monotone h4.le
        have hq2 := minkowskiQuestionMark_monotone hm12.le
        have := minkowskiQuestionMark_monotone (le_trans h2.le hm2_ge)
        rw [abs_of_nonpos (sub_nonpos.mpr hq2), abs_of_nonneg (sub_nonneg.mpr (by linarith))]
        linarith
    · have hm_last : medVal x t (r + 1) = finEvalInt 0 (cfDigit x) (t + 1) := by
        rw [heq_a, medVal_last hx0 hx1 hirr ht1]
      have hqm_split :
          |minkowskiQuestionMark (medVal x t (r + 1)) - minkowskiQuestionMark (x + δ)| ≤
            |minkowskiQuestionMark (x + δ) - minkowskiQuestionMark x| ∧
          |minkowskiQuestionMark (finEvalInt 0 (cfDigit x) (t + 1)) - minkowskiQuestionMark x| ≤
            |minkowskiQuestionMark (x + δ) - minkowskiQuestionMark x| := by
        rw [hm_last]
        rcases hord with ⟨_, _, h2, _, h4, _⟩ | ⟨_, _, h2, _, h4, _⟩
        · rw [hm_last] at h2
          have hq1 := minkowskiQuestionMark_monotone h2.le
          have hq2 := minkowskiQuestionMark_monotone h4.le
          rw [abs_of_nonneg (sub_nonneg.mpr hq1), abs_of_nonpos (sub_nonpos.mpr hq2),
            abs_of_nonpos (sub_nonpos.mpr (hq1.trans hq2))]; constructor <;> linarith
        · rw [hm_last] at h4
          have hq1 := minkowskiQuestionMark_monotone h2.le
          have hq2 := minkowskiQuestionMark_monotone h4.le
          rw [abs_of_nonpos (sub_nonpos.mpr hq2), abs_of_nonneg (sub_nonneg.mpr hq1),
            abs_of_nonneg (sub_nonneg.mpr (hq1.trans hq2))]; constructor <;> linarith
      have hdx_split : |(x + δ) - x| =
          |medVal x t (r + 1) - (x + δ)| + |finEvalInt 0 (cfDigit x) (t + 1) - x| := by
        rw [hm_last]
        rcases hord with ⟨_, _, h2, _, h4, _⟩ | ⟨_, _, h2, _, h4, _⟩
        · rw [hm_last] at h2
          rw [abs_of_neg (by linarith), abs_of_pos (by linarith), abs_of_neg (by linarith)]; ring
        · rw [hm_last] at h4
          rw [abs_of_pos (by linarith), abs_of_neg (by linarith), abs_of_pos (by linarith)]; ring
      by_cases hy_eq : x + δ = medVal x t r
      · refine hfrom_lower (le_trans ?_ hqm_split.1)
        rw [hy_eq, abs_minkowskiQuestionMark_medVal_succ_sub hx0 hx1 hirr ht1 r]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ _))
      · have hstrict : (medVal x t r < x + δ ∧ x + δ < medVal x t (r + 1)) ∨
            (medVal x t (r + 1) < x + δ ∧ x + δ < medVal x t r) := by
          rcases hord with ⟨_, h1, h2, _, _, _⟩ | ⟨_, _, _, _, h4, h5⟩
          · exact Or.inl ⟨lt_of_le_of_ne h1 (Ne.symm hy_eq), h2⟩
          · exact Or.inr ⟨h4, lt_of_le_of_ne h5 hy_eq⟩
        obtain ⟨w, hw, hMw⟩ := exists_mobiusVal_eq hx0 hx1 hirr t hstrict
        by_cases hw1 : 1 ≤ w
        · refine hfrom_lower (le_trans ?_ hqm_split.1)
          rw [← hMw, abs_minkowskiQuestionMark_medVal_succ_sub_mobiusVal hx0 hx1 hirr ht1 r hw.le]
          have h12 : minkowskiQuestionMark (1 / (1 + w)) ≤ 1 / 2 := by
            rw [← minkowskiQuestionMark_rat_witness.1]
            exact minkowskiQuestionMark_monotone
              ((div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith))
          rw [pow_succ, show 1 / ((2 : ℝ) ^ (partialQuotSum x t + r) * 2) =
            (1 / 2) / (2 : ℝ) ^ (partialQuotSum x t + r) by ring]
          gcongr; linarith
        · refine hgoal_fmt (t + 2) (by omega) ?_
          rw [show t + 2 - 1 = t + 1 by omega, hxy_abs]
          exact lower_mobius_last_step hx0 hx1 hirr ht1 heq_a hw (lt_of_not_ge hw1) hMw hxy_ne
            hqm_split hdx_split

/-- **Lemma 3.1** (`\label{derlemlow}` / `\label{derlemloweq}`): for irrational `x ∈ (0, 1)` and
sufficiently small `δ ≠ 0`, there exists `t ≥ 1` such that
`⟨A_t⟩ ⟨A_{t-1}⟩ / 2^{S_x(t) + 4} ≤ (?(x + δ) - ?(x)) / δ`. -/
theorem lemma_derlemlow {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x) :
    ∃ η > 0, ∀ δ : ℝ, δ ≠ 0 → |δ| < η →
      ∃ t : ℕ, 1 ≤ t ∧
        ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) *
          ((GenContFract.continuant (cfPrefix x (t - 1)) : ℕ) : ℝ) /
          (2 : ℝ) ^ (partialQuotSum x t + 4) ≤
        (minkowskiQuestionMark (x + δ) - minkowskiQuestionMark x) / δ := by
  simpa using lemma_derlemlow_strong hx0 hx1 hirr 1

/-! ### Lemma 3.3: Symmetric Zero-Derivative Characterization -/

private lemma sqrt_two_pow_sq (n : ℕ) : ((Real.sqrt 2) ^ n) ^ 2 = (2 : ℝ) ^ n := by
  rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma two_pow_div_two_le_sqrt_two_pow (a : ℕ) : (2 : ℝ) ^ (a / 2) ≤ (Real.sqrt 2) ^ a := by
  have h1 : (2 : ℝ) ^ (a / 2) = (Real.sqrt 2) ^ (2 * (a / 2)) := by
    rw [pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact h1 ▸ pow_le_pow_right₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
    (Nat.mul_div_le a 2)

private lemma add_one_le_sqrt_two_pow {a : ℕ} (ha : 100 ≤ a) : (a : ℝ) + 1 ≤ (Real.sqrt 2) ^ a := by
  have hnat : ∀ m : ℕ, 4 ≤ m → 2 * m + 2 ≤ 2 ^ m := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => decide | succ j _ ih => rw [pow_succ 2 j]; omega
  have hle : (a : ℝ) + 1 ≤ (2 : ℝ) ^ (a / 2) := by
    exact_mod_cast le_trans (by omega : a + 1 ≤ 2 * (a / 2) + 2) (hnat (a / 2) (by omega))
  exact hle.trans (two_pow_div_two_le_sqrt_two_pow a)

private lemma mul_add_two_le_hundred_sqrt_two_pow {a : ℕ} (ha : 100 ≤ a) :
    ((a : ℝ) + 2) * ((a : ℝ) + 1) ≤ 100 * (Real.sqrt 2) ^ a := by
  have hnat : ∀ m : ℕ, 2 ≤ m → (2 * m + 3) * (2 * m + 2) ≤ 100 * 2 ^ m := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => decide | succ j hj ih => rw [pow_succ 2 j]; nlinarith
  have hle : ((a : ℝ) + 2) * ((a : ℝ) + 1) ≤ 100 * (2 : ℝ) ^ (a / 2) := by
    exact_mod_cast (Nat.mul_le_mul (by omega) (by omega)).trans (hnat (a / 2) (by omega))
  exact hle.trans (mul_le_mul_of_nonneg_left (two_pow_div_two_le_sqrt_two_pow a) (by norm_num))

/-- **Lemma 3.3** (`\label{derlemsym}` / `\label{derlemsymeq}`): for an irrational `x ∈ (0, 1)`,
the Minkowski question-mark function has derivative `0` at `x` if and only if
`⟨A_t⟩ / (√2)^{S_x(t)} → 0` as `t → ∞`. -/
theorem lemma_derlemsym {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x) :
    HasDerivAt minkowskiQuestionMark 0 x ↔
      Tendsto
        (fun t : ℕ ↦ ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) /
          (Real.sqrt 2) ^ (partialQuotSum x t))
        atTop (𝓝 0) := by
  have hd : ∀ i, 1 ≤ i → 1 ≤ cfDigit x i := fun _ hi ↦ cfDigit_pos_of_irrational hx0 hx1 hirr hi
  have hx_eq := eq_infEvalInt_of_irrational hx0 hx1 hirr
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  set f : ℕ → ℝ := fun n ↦ (cfDenSeq (cfDigit x) n : ℝ) / (Real.sqrt 2) ^ (partialQuotSum x n)
  set g : ℕ → ℝ := fun n ↦
    (cfDenSeq (cfDigit x) (n - 1) : ℝ) / (Real.sqrt 2) ^ (partialQuotSum x n)
  have hf_nn : ∀ n, 0 ≤ f n := fun _ ↦ by dsimp [f]; positivity
  have hg_nn : ∀ n, 0 ≤ g n := fun _ ↦ by dsimp [g]; positivity
  constructor
  · intro hderiv
    have hg_tend : Tendsto g atTop (𝓝 0) := by
      rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds] at hderiv
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨η, hη, hslope⟩ := hderiv (ε ^ 2) (by positivity)
      have hconv : Tendsto (finEvalInt 0 (cfDigit x)) atTop (𝓝 x) := by
        have h := tendsto_finEvalInt 0 hd; rwa [← hx_eq] at h
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv η hη
      refine ⟨N + 1, fun t ht ↦ ?_⟩
      have hne : finEvalInt 0 (cfDigit x) (t - 1) - x ≠ 0 :=
        sub_ne_zero.mpr (convergent_ne hx0 hx1 hirr (t - 1)).symm
      have hsl := hslope hne (by simpa [Real.dist_eq] using hN (t - 1) (by omega))
      simp only [smul_eq_mul, inv_mul_eq_div, add_sub_cancel, Real.dist_eq, sub_zero] at hsl
      have hlow := convergent_slope_lower hx0 hx1 hirr (t - 1)
      rw [show t - 1 + 1 = t by omega] at hlow
      have hq_mono : (cfDenSeq (cfDigit x) (t - 1) : ℝ) ≤ (cfDenSeq (cfDigit x) t : ℝ) := by
        exact_mod_cast cfDenSeq_mono (fun _ hj _ ↦ hd _ hj) (by omega)
      have hsq_lt : (g t) ^ 2 < ε ^ 2 := by
        dsimp [g]; rw [div_pow, sqrt_two_pow_sq]
        have h1 : (cfDenSeq (cfDigit x) (t - 1) : ℝ) ^ 2 / (2 : ℝ) ^ partialQuotSum x t ≤
            (cfDenSeq (cfDigit x) t : ℝ) * (cfDenSeq (cfDigit x) (t - 1) : ℝ) /
              (2 : ℝ) ^ partialQuotSum x t := by rw [sq]; gcongr
        linarith [(le_abs_self _).trans_lt hsl]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nn t)]; nlinarith [hg_nn t]
    simp_rw [continuant_cfPrefix]; change Tendsto f atTop (𝓝 0)
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨c₀, hc₀, hinf⟩ := hnot
    set c : ℝ := c₀ / 2
    have hc : 0 < c := by positivity
    have hinf' : ∀ M : ℕ, ∃ t ≥ M, c < f t := fun M ↦ by
      obtain ⟨t, ht, hge⟩ := hinf M
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nn t)] at hge
      exact ⟨t, ht, by dsimp [c]; linarith⟩
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hg_tend (c / 100) (by positivity)
    set N : ℕ := max 2 N₀
    have hg_lt : ∀ n : ℕ, N ≤ n → g n < c / 100 := fun n hn ↦ by
      have h := hN₀ n (by omega)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nn n)] at h
    have hstep : ∀ m : ℕ, N + 1 ≤ m → c < f m →
        c < f (m - 1) ∧ cfDigit x m + 1 ≤ cfDigit x (m - 1) := fun m hm hfm ↦ by
      set am : ℝ := (cfDigit x m : ℝ)
      set am1 : ℝ := (cfDigit x (m - 1) : ℝ)
      set s : ℝ := (Real.sqrt 2) ^ (cfDigit x m)
      have hS_m : partialQuotSum x m = partialQuotSum x (m - 1) + cfDigit x m := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
        rw [Nat.add_sub_cancel, partialQuotSum_succ]
      have hqm_le : (cfDenSeq (cfDigit x) m : ℝ) ≤
          (am + 1) * (cfDenSeq (cfDigit x) (m - 1) : ℝ) := by
        have h := cfDenSeq_succ_le hx0 hx1 hirr (n := m - 1) (by omega)
        rw [show m - 1 + 1 = m by omega] at h; dsimp [am]; exact_mod_cast h
      have hqm1_le : (cfDenSeq (cfDigit x) (m - 1) : ℝ) ≤
          (am1 + 1) * (cfDenSeq (cfDigit x) (m - 2) : ℝ) := by
        have h := cfDenSeq_succ_le hx0 hx1 hirr (n := m - 2) (by omega)
        rw [show m - 2 + 1 = m - 1 by omega] at h; dsimp [am1]; exact_mod_cast h
      have hgm := hg_lt m (by omega); have hgm1 := hg_lt (m - 1) (by omega)
      have hfm_le : f m ≤ (am + 1) * g m := by dsimp [f, g]; rw [← mul_div_assoc]; gcongr
      have ham_ge : 100 ≤ cfDigit x m := by
        have h1 : c < (am + 1) * (c / 100) := by
          linarith [mul_lt_mul_of_pos_left hgm (by positivity : (0 : ℝ) < am + 1)]
        have h2 : 100 < cfDigit x m + 1 := by
          have : (100 : ℝ) < am + 1 := by nlinarith
          dsimp [am] at this; exact_mod_cast this
        omega
      have hgm_eq : g m = f (m - 1) / s := by dsimp [f, g, s]; rw [hS_m, pow_add, div_div]
      have hfm_prev : c < f (m - 1) := by
        have hdiv : (am + 1) / s ≤ 1 :=
          (div_le_one (by positivity)).mpr (add_one_le_sqrt_two_pow ham_ge)
        have hle1 : (am + 1) * g m ≤ f (m - 1) := by
          rw [hgm_eq, mul_div_left_comm]
          nlinarith [mul_le_mul_of_nonneg_right hdiv (hf_nn (m - 1))]
        linarith
      have hdigit_inc : cfDigit x m + 1 ≤ cfDigit x (m - 1) := by
        have hfm1_le : f (m - 1) ≤ (am1 + 1) * g (m - 1) := by
          dsimp [f, g]; rw [show m - 1 - 1 = m - 2 by omega, ← mul_div_assoc]; gcongr
        have hchain : s * c / ((am1 + 1) * (am + 1)) < c / 100 := by
          have h1 : s * c / ((am1 + 1) * (am + 1)) < s * f m / ((am1 + 1) * (am + 1)) := by gcongr
          have h2 : s * f m / ((am1 + 1) * (am + 1)) ≤ g (m - 1) := by
            refine (show s * f m / ((am1 + 1) * (am + 1)) ≤
              s * ((am + 1) * g m) / ((am1 + 1) * (am + 1)) by gcongr).trans ?_
            rw [hgm_eq, show s * ((am + 1) * (f (m - 1) / s)) / ((am1 + 1) * (am + 1)) =
                f (m - 1) / (am1 + 1) by
              field_simp [(by positivity : (0 : ℝ) < am1 + 1).ne',
                (by positivity : (0 : ℝ) < am + 1).ne', (by positivity : s ≠ 0)]]
            exact (div_le_iff₀ (by positivity)).mpr (by linarith)
          linarith
        have h100 : 100 * s < (am1 + 1) * (am + 1) := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at hchain; nlinarith
        by_contra hnot_inc
        have hle_R : am1 ≤ am := by dsimp [am1, am]; exact_mod_cast (by omega :
          cfDigit x (m - 1) ≤ cfDigit x m)
        nlinarith [mul_add_two_le_hundred_sqrt_two_pow ham_ge]
      exact ⟨hfm_prev, hdigit_inc⟩
    obtain ⟨t, ht_ge, hft⟩ := hinf' (N + cfDigit x N + 1)
    have hdesc : ∀ k ≤ t - N, c < f (t - k) ∧ cfDigit x t + k ≤ cfDigit x (t - k) := fun k hk ↦ by
      induction k with
      | zero => simpa using hft
      | succ k ih =>
        obtain ⟨hfk, hdk⟩ := ih (by omega)
        obtain ⟨hf_next, hd_next⟩ := hstep (t - k) (by omega) hfk
        rw [show t - k - 1 = t - (k + 1) by omega] at hf_next hd_next
        exact ⟨hf_next, by omega⟩
    have hfinal := (hdesc (t - N) le_rfl).2
    rw [show t - (t - N) = N by omega] at hfinal; omega
  · intro htend
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hsq_tend : Tendsto
        (fun t : ℕ ↦ 4 * (((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) /
          (Real.sqrt 2) ^ (partialQuotSum x t)) ^ 2)
        atTop (𝓝 0) := by simpa using (htend.pow 2).const_mul (4 : ℝ)
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hsq_tend ε hε
    obtain ⟨η, hη, hup⟩ := lemma_derlemup_strong hx0 hx1 hirr T
    refine ⟨η, hη, fun δ hδ hdist ↦ ?_⟩
    obtain ⟨t, htT, hbound⟩ := hup δ (by simpa using hδ) (by simpa [Real.dist_eq] using hdist)
    have hT_t := hT t htT
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hT_t
    have hterm_eq : ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) ^ 2 /
          (2 : ℝ) ^ ((partialQuotSum x t : ℤ) - 2) =
        4 * (((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) /
          (Real.sqrt 2) ^ (partialQuotSum x t)) ^ 2 := by
      rw [two_pow_zpow_sub_two, div_pow, sqrt_two_pow_sq]; ring
    have hslope_nn : 0 ≤ (minkowskiQuestionMark (x + δ) - minkowskiQuestionMark x) / δ := by
      have := qm_slope_nonneg x (x + δ); rwa [add_sub_cancel_left] at this
    simp only [smul_eq_mul, inv_mul_eq_div, Real.dist_eq, sub_zero, abs_of_nonneg hslope_nn]
    linarith

end Papers.arxiv_2107_00461
