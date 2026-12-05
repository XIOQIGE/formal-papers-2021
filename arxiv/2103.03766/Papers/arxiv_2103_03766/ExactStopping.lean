module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anni Sapountzi, Sandjai Bhulai, Ilja
   Cornelisz, Chris van Klaveren, "Personalized Stopping Rules in Bayesian Adaptive Mastery
   Assessment", arXiv:2103.03766v1, https://arxiv.org/abs/2103.03766v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_03766.DualBellman

/-!
# Exact Optimal Stopping at the Section 4.3 Student States

Formalization of the verified 4-step dynamic programming certificate establishing that stopping is
the exact optimal Bellman action at both `stateS2` and `stateS1` for
$d = 20$, $\eta = 0.8$, $\xi = 0.5$.

## Main declarations

- `Papers.«arxiv-2103.03766».continuationOp_optimalValue_stateS2_gt`,
  `Papers.«arxiv-2103.03766».optimalValue_stateS2_eq`,
  `Papers.«arxiv-2103.03766».optimalDecision_stateS2_stop`,
  `Papers.«arxiv-2103.03766».continuationOp_optimalValue_stateS1_gt`,
  `Papers.«arxiv-2103.03766».optimalValue_stateS1_eq`,
  `Papers.«arxiv-2103.03766».optimalDecision_stateS1_stop`,
  `Papers.«arxiv-2103.03766».expectScoreParam_stateS1_bounds`,
  `Papers.«arxiv-2103.03766».expectScoreParam_stateS2_bounds`,
  `Papers.«arxiv-2103.03766».section43_stopping_claim_refuted`,
  `Papers.«arxiv-2103.03766».standingHypotheses_nonvacuous`.

## Source correspondence

- `paper.tex` (`arXiv:2103.03766v1`), Section 4.3:
  - Exact Bellman stopping decisions at $s_2 = (6, 4, 10, 12)$ and $s_1 = (8, 2, 10, 12)$:
    `continuationOp_optimalValue_stateS2_gt`, `optimalValue_stateS2_eq`,
    `optimalDecision_stateS2_stop`, `continuationOp_optimalValue_stateS1_gt`,
    `optimalValue_stateS1_eq`, `optimalDecision_stateS1_stop`,
    `section43_stopping_claim_refuted`, `standingHypotheses_nonvacuous`.

## Formalization Notes

- Under the exact Bellman optimality equation with $d = 20$, $\eta = 0.8$, $\xi = 0.5$, both
  $s_2 = (6, 4, 10, 12)$ and $s_1 = (8, 2, 10, 12)$ satisfy $Q(V^\ast)(s) > 2.5 = \xi / (1 - \eta)$,
  so $V^\ast(s_2) = V^\ast(s_1) = 2.5$ and the optimal decision is stop (`optimalDecision = false`),
  contrary to the Section 4.3 affine ansatz claim (`paper.tex:303-305`) that $s_2$ continues
  while $s_1$ stops.
-/

@[expose] public section

namespace Papers.arxiv_2103_03766

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

private lemma infoState_eq_exact {s₁ s₂ : InfoState} (hα : infoAlpha s₁ = infoAlpha s₂)
    (hβ : infoBeta s₁ = infoBeta s₂) (hn : infoN s₁ = infoN s₂)
    (hγ : infoGamma s₁ = infoGamma s₂) : s₁ = s₂ := by
  rcases s₁ with ⟨⟨a₁, _⟩, ⟨b₁, _⟩, ⟨n₁, _⟩, ⟨g₁, _⟩⟩
  rcases s₂ with ⟨⟨a₂, _⟩, ⟨b₂, _⟩, ⟨n₂, _⟩, ⟨g₂, _⟩⟩
  simp only [infoAlpha_def, infoBeta_def, infoN_def, infoGamma_def] at hα hβ hn hγ
  subst hα hβ hn hγ; rfl

/-! ### Exact 4-step DP certificate and optimal stopping at `stateS2` and `stateS1` -/

section ExactStoppingDecisions

private lemma infoAlpha_stateS2 : infoAlpha stateS2 = 6 := rfl
private lemma infoBeta_stateS2 : infoBeta stateS2 = 4 := rfl
private lemma infoN_stateS2 : infoN stateS2 = 10 := rfl
private lemma infoGamma_stateS2 : infoGamma stateS2 = 12 := rfl
private lemma infoAlpha_stateS1 : infoAlpha stateS1 = 8 := rfl
private lemma infoBeta_stateS1 : infoBeta stateS1 = 2 := rfl
private lemma infoN_stateS1 : infoN stateS1 = 10 := rfl
private lemma infoGamma_stateS1 : infoGamma stateS1 = 12 := rfl

private lemma expectResponseDecay_ge_one_sub {d n g : ℝ} (hd : 0 < d) (hn : 1 < n) (hg : 0 < g) :
    1 - g / (d * (n - 1)) ≤ expectResponseDecay d n g := by
  rw [expectResponseDecay_eq_of_ne_one hd (lt_trans zero_lt_one hn) hn.ne' hg]
  have hpow : 0 ≤ (g / (g + d)) ^ (n - 1) := Real.rpow_nonneg (div_pos hg (add_pos hg hd)).le _
  have hmul : (g / (d * (n - 1))) * (1 - (g / (g + d)) ^ (n - 1)) ≤ g / (d * (n - 1)) :=
    mul_le_of_le_one_right (div_nonneg hg.le (mul_pos hd (sub_pos.mpr hn)).le) (by linarith)
  linarith

private noncomputable def gridGamma (j : ℕ) : ℝ := 12 * (9 / 8 : ℝ) ^ j

private noncomputable def gridState (t c j : ℕ) : InfoState :=
  mkInfoState (6 + c : ℕ) (4 + (t - c) : ℕ) (10 + t : ℕ) (gridGamma j)
    (by positivity) (by positivity) (by positivity) (by dsimp [gridGamma]; positivity)

private def pHiList : List ℕ :=
  [10000, 8889, 7902, 7024, 6243, 5550, 4933, 4385, 3898, 3465, 3080, 2738,
   2434, 2163, 1923, 1709, 1520, 1351, 1201, 1067, 949, 843, 750, 667,
   593, 527, 468, 416, 370, 329, 293, 260, 231, 206, 183, 163,
   145, 129, 114, 102, 90, 80, 72, 64, 57, 50, 45, 40,
   36, 32, 28, 25, 22, 20, 18, 16, 14, 13, 11, 10,
   9, 8, 7, 6, 6, 5, 5, 4, 4, 3, 3, 3,
   3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private def u4Tab : List (List ℕ) :=
  [[6089, 6175, 6272, 6383, 6509, 6654, 6820, 7010, 7227, 7477, 7764],
   [3714, 3783, 3864, 3957, 4065, 4192, 4340, 4514, 4718, 4959, 5243],
   [2128, 2167, 2214, 2268, 2334, 2413, 2508, 2625, 2768, 2946, 3167],
   [1265, 1282, 1303, 1329, 1360, 1398, 1444, 1503, 1577, 1673, 1799],
   [791, 799, 809, 821, 836, 854, 876, 905, 942, 990, 1054]]

private def u3Tab : List (List ℕ) :=
  [[4695, 4798, 4917, 5052, 5208, 5391, 5620, 5970, 6767, 9515, 21134],
   [2232, 2318, 2416, 2531, 2666, 2826, 3035, 3380, 4232, 7305, 20490],
   [461, 526, 600, 687, 789, 912, 1081, 1390, 2243, 5519, 19846],
   [0, 0, 0, 0, 0, 0, 0, 0, 828, 4207, 19201]]

private def u2Tab : List (List ℕ) :=
  [[3151, 3276, 3421, 3594, 3811, 4133, 4748, 6226, 10042, 18253, 20886],
   [528, 639, 769, 925, 1126, 1441, 2080, 3685, 7923, 17128, 20200],
   [0, 0, 0, 0, 0, 0, 0, 1620, 6124, 16004, 19515]]

private def u1Tab : List (List ℕ) :=
  [[1391, 1556, 1762, 2053, 2544, 3515, 5561, 9565, 15396, 17883, 20609],
   [0, 0, 0, 0, 0, 729, 2930, 7328, 13795, 16697, 19877]]

private def allUpTo : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allUpTo n f

private lemma allUpTo_eq_true {n : ℕ} {f : ℕ → Bool} (h : allUpTo n f = true) :
    ∀ k < n, f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    simp only [allUpTo, Bool.and_eq_true] at h
    intro k hk; rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h.2 k hlt
    · exact h.1

private def sumUpTo : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => f n + sumUpTo n f

private def telDiffSumNatAux (w row : List ℕ) (n j : ℕ) : ℕ :=
  sumUpTo 10 fun m ↦
    if j < m then (row.getD (m + 1) 25000 - row.getD m 25000) * w.getD ((m - j) * n) 10000
    else 0

private def telBoundNatAux (w row : List ℕ) (n j : ℕ) : ℕ :=
  if j = 10 then 25000 * 10000
  else row.getD (j + 1) 25000 * 10000 + telDiffSumNatAux w row n j +
    (25000 - row.getD 10 25000) * w.getD ((10 - j) * n) 10000

private def telDiffSumNat (row : List ℕ) (n j : ℕ) : ℕ := telDiffSumNatAux pHiList row n j

private def telBoundNat (row : List ℕ) (n j : ℕ) : ℕ := telBoundNatAux pHiList row n j

private def isNondecBounded (row : List ℕ) : Bool :=
  decide (row.length = 11) &&
    allUpTo 10 (fun m ↦ decide (row.getD m 25000 ≤ row.getD (m + 1) 25000)) &&
    decide (row.getD 10 25000 ≤ 25000)

private def checkStep4One (c j u : ℕ) : Bool :=
  if u = 25000 then true
  else if 25000 < u then false
  else
    let a : ℕ := 6 + c
    let S8 : ℕ := 8 ^ j
    let S9 : ℕ := 9 ^ j
    let D : ℕ := 65 * S8 - 3 * S9
    let Q : ℕ := 1300 * S8 ^ 2 + 3 * S9 ^ 2 - 120 * S8 * S9
    decide (3 * S9 ≤ 65 * S8) &&
      decide (120 * S8 * S9 ≤ 1300 * S8 ^ 2 + 3 * S9 ^ 2) &&
      decide (5 * 10000 * (455 * S8) ≤ 2 * u * 910 * S8 + 5 * 10000 * (a * D)) &&
      decide (25 * 10000 ^ 2 * (91 * a * (a + 1) * Q) +
          20 * 10000 * u * (455 * S8) * (27300 * S8) ≤
        4 * u ^ 2 * (24843000 * S8 ^ 2) +
          25 * 10000 ^ 2 * (30 * (a * D) ^ 2) +
          20 * 10000 * u * (a * D) * (27300 * S8))

private def checkStepOne (t c j : ℕ) (uNext : List (List ℕ)) (u : ℕ) : Bool :=
  let n := 10 + t; let a := 6 + c; let b := 4 + (t - c)
  let enext := a * telBoundNat (uNext.getD (c + 1) []) n j + b * telBoundNat (uNext.getD c []) n j
  let decNum := 5 * (n - 1) * 8 ^ j - 3 * 9 ^ j
  decide (5 * (a + b) * (n - 1) * 8 ^ j * 10000 * 10000 + 8 * (n - 1) * 8 ^ j * enext ≤
    10 * (a + b) * (n - 1) * 8 ^ j * 10000 * u + 2 * a * decNum * 10000 * 10000)

private lemma okPHi :
    allUpTo 131 (fun k ↦ decide (8 ^ k * 10000 ≤ pHiList.getD k 10000 * 9 ^ k)) = true := by
  decide

private lemma okU4Mono : allUpTo 5 (fun c ↦ isNondecBounded (u4Tab.getD c [])) = true := by decide
private lemma okU3Mono : allUpTo 4 (fun c ↦ isNondecBounded (u3Tab.getD c [])) = true := by decide
private lemma okU2Mono : allUpTo 3 (fun c ↦ isNondecBounded (u2Tab.getD c [])) = true := by decide
private lemma okU1Mono : allUpTo 2 (fun c ↦ isNondecBounded (u1Tab.getD c [])) = true := by decide

private lemma okU4 :
    allUpTo 5 (fun c ↦ allUpTo 11 (fun j ↦ checkStep4One c j ((u4Tab.getD c []).getD j 25000))) =
      true := by decide

private lemma okU3 :
    allUpTo 4 (fun c ↦ allUpTo 11 (fun j ↦
      checkStepOne 3 c j u4Tab ((u3Tab.getD c []).getD j 25000))) = true := by decide

private lemma okU2 :
    allUpTo 3 (fun c ↦ allUpTo 11 (fun j ↦
      checkStepOne 2 c j u3Tab ((u2Tab.getD c []).getD j 25000))) = true := by decide

private lemma okU1 :
    allUpTo 2 (fun c ↦ allUpTo 11 (fun j ↦
      checkStepOne 1 c j u2Tab ((u1Tab.getD c []).getD j 25000))) = true := by decide

private lemma ok0 :
    5 * 10 * 9 * 10000 * 10000 +
      8 * 9 * (6 * telBoundNat (u1Tab.getD 1 []) 10 0 + 4 * telBoundNat (u1Tab.getD 0 []) 10 0) <
      2 * 6 * (5 * 9 * 8 ^ 0 - 3 * 9 ^ 0) * 10000 * 10000 := by decide

private lemma pHi_ge {k : ℕ} (hk : k ≤ 130) :
    (8 / 9 : ℝ) ^ k ≤ (pHiList.getD k 10000 : ℝ) / 10000 := by
  have hnat : 8 ^ k * 10000 ≤ pHiList.getD k 10000 * 9 ^ k :=
    of_decide_eq_true (allUpTo_eq_true okPHi k (by omega))
  have hreal : (8 : ℝ) ^ k * 10000 ≤ (pHiList.getD k 10000 : ℝ) * 9 ^ k := by exact_mod_cast hnat
  rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

private lemma sumUpTo_eq_finset {n : ℕ} (f : ℕ → ℕ) :
    ((sumUpTo n f : ℕ) : ℝ) = ∑ k ∈ Finset.range n, (f k : ℝ) := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih => simp only [sumUpTo, Nat.cast_add, ih, Finset.sum_range_succ]; ring

private lemma expectScorePost_grid_lo {a b n j : ℕ} (ha : 0 < a) (hn : 1 < n)
    {s : InfoState} (hα : infoAlpha s = a) (hβ : infoBeta s = b)
    (hN : infoN s = n) (hγ : infoGamma s = gridGamma j) :
    (a : ℝ) / (a + b) * ((5 * (n - 1) * 8 ^ j - 3 * 9 ^ j : ℕ) : ℝ) /
        (5 * ((n - 1 : ℕ) : ℝ) * 8 ^ j) ≤
      expectScorePost 20 (infoAlpha s) (infoBeta s) (infoN s) (infoGamma s) := by
  have h1 := expectResponseDecay_ge_one_sub (d := 20) (n := infoN s) (g := infoGamma s)
    (by norm_num) (by rw [hN]; exact_mod_cast hn) (infoGamma_pos s)
  have hg_eq : infoGamma s = 12 * (9 ^ j : ℝ) / 8 ^ j := by
    rw [hγ]; dsimp [gridGamma]; rw [div_pow]; ring
  rw [expectScorePost_def, hα, hβ, hN]
  have hsub_le : ((5 * (n - 1) * 8 ^ j - 3 * 9 ^ j : ℕ) : ℝ) / (5 * ((n - 1 : ℕ) : ℝ) * 8 ^ j) ≤
      expectResponseDecay 20 n (infoGamma s) := by
    rcases le_or_gt (3 * 9 ^ j) (5 * (n - 1) * 8 ^ j) with hle | hgt
    · rw [Nat.cast_sub hle, hg_eq]
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
      have heq : (((5 * (n - 1) * 8 ^ j : ℕ) : ℝ) - ((3 * 9 ^ j : ℕ) : ℝ)) /
          (5 * ((n - 1 : ℕ) : ℝ) * 8 ^ j) =
          1 - 12 * (9 ^ j : ℝ) / 8 ^ j / (20 * ((n : ℝ) - 1)) := by
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hn1]
        have hpos : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
        field_simp [hpos]; ring
      rw [heq]; rw [hN, hg_eq] at h1; exact h1
    · rw [Nat.sub_eq_zero_of_le hgt.le, Nat.cast_zero, zero_div]
      exact (expectResponseDecay_pos (by norm_num) (by positivity) (infoGamma_pos s)).le
  calc (a : ℝ) / (a + b) * ((5 * (n - 1) * 8 ^ j - 3 * 9 ^ j : ℕ) : ℝ) /
        (5 * ((n - 1 : ℕ) : ℝ) * 8 ^ j)
      = (a : ℝ) / (a + b) * (((5 * (n - 1) * 8 ^ j - 3 * 9 ^ j : ℕ) : ℝ) /
          (5 * ((n - 1 : ℕ) : ℝ) * 8 ^ j)) := by ring
    _ ≤ (a : ℝ) / (a + b) * expectResponseDecay 20 n (infoGamma s) :=
        mul_le_mul_of_nonneg_left hsub_le (by positivity)

private lemma u4_moment_eval {c j : ℕ} (hc : c ≤ 4) {S8 S9 : ℝ} (hS8 : 0 < S8)
    (hS8_def : S8 = (8 ^ j : ℕ)) (hS9_def : S9 = (9 ^ j : ℕ)) :
    (1 / 2 - infoAlpha (gridState 4 c j) /
        (infoAlpha (gridState 4 c j) + infoBeta (gridState 4 c j)) *
        (1 - infoGamma (gridState 4 c j) / (20 * (infoN (gridState 4 c j) - 1))) =
      (455 * S8 - (6 + c : ℝ) * (65 * S8 - 3 * S9)) / (910 * S8)) ∧
    (infoAlpha (gridState 4 c j) * (infoAlpha (gridState 4 c j) + 1) /
          ((infoAlpha (gridState 4 c j) + infoBeta (gridState 4 c j)) *
            (infoAlpha (gridState 4 c j) + infoBeta (gridState 4 c j) + 1)) *
          (1 - 2 * infoGamma (gridState 4 c j) / (20 * (infoN (gridState 4 c j) - 1)) +
            infoGamma (gridState 4 c j) ^ 2 / (20 ^ 2 * (infoN (gridState 4 c j) - 1) *
              (infoN (gridState 4 c j) - 2))) -
          (infoAlpha (gridState 4 c j) /
            (infoAlpha (gridState 4 c j) + infoBeta (gridState 4 c j)) *
            (1 - infoGamma (gridState 4 c j) / (20 * (infoN (gridState 4 c j) - 1)))) ^ 2 =
      (91 * (6 + c : ℝ) * (6 + c + 1) * (1300 * S8 ^ 2 - 120 * S8 * S9 + 3 * S9 ^ 2) -
        30 * ((6 + c : ℝ) * (65 * S8 - 3 * S9)) ^ 2) / (24843 * 1000 * S8 ^ 2)) := by
  have ha : infoAlpha (gridState 4 c j) = 6 + (c : ℝ) := by simp [gridState]
  have hb : infoBeta (gridState 4 c j) = 8 - (c : ℝ) := by
    simp only [gridState, infoBeta_mkInfoState, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_sub (by omega : c ≤ 4)]; ring
  have hn : infoN (gridState 4 c j) = 14 := by
    simp only [gridState, infoN_mkInfoState]; norm_num
  have hg : infoGamma (gridState 4 c j) = 12 * S9 / S8 := by
    simp only [gridState, infoGamma_mkInfoState, gridGamma, hS8_def, hS9_def, div_pow,
      Nat.cast_pow, Nat.cast_ofNat]; ring
  rw [ha, hb, hn, hg]
  refine ⟨?_, ?_⟩
  · field_simp [hS8.ne']; ring
  · field_simp [hS8.ne']; ring

private lemma u4_cs_bound {c j u : ℕ} (hc : c ≤ 4)
    (hchk2 :
        ((3 * 9 ^ j ≤ 65 * 8 ^ j ∧ 120 * 8 ^ j * 9 ^ j ≤ 1300 * (8 ^ j) ^ 2 + 3 * (9 ^ j) ^ 2) ∧
          50000 * (455 * 8 ^ j) ≤
          2 * u * 910 * 8 ^ j + 50000 * ((6 + c) * (65 * 8 ^ j - 3 * 9 ^ j))) ∧
        2500000000 * (91 * (6 + c) * (6 + c + 1) *
          (1300 * (8 ^ j) ^ 2 + 3 * (9 ^ j) ^ 2 - 120 * 8 ^ j * 9 ^ j)) +
          200000 * u * (455 * 8 ^ j) * (27300 * 8 ^ j) ≤
        4 * u ^ 2 * (24843000 * (8 ^ j) ^ 2) +
          2500000000 * (30 * ((6 + c) * (65 * 8 ^ j - 3 * 9 ^ j)) ^ 2) +
          200000 * u * ((6 + c) * (65 * 8 ^ j - 3 * 9 ^ j)) * (27300 * 8 ^ j)) :
    dualOptimalValue 20 (4 / 5) (1 / 2) (gridState 4 c j) ≤ (u : ℝ) / 10000 := by
  have hd : (0 : ℝ) < 20 := by norm_num
  have hη0 : (0 : ℝ) ≤ 4 / 5 := by norm_num
  have hη1 : (4 / 5 : ℝ) < 1 := by norm_num
  obtain ⟨S8, hS8_def⟩ : ∃ S8 : ℝ, S8 = (8 ^ j : ℕ) := ⟨_, rfl⟩
  obtain ⟨S9, hS9_def⟩ : ∃ S9 : ℝ, S9 = (9 ^ j : ℕ) := ⟨_, rfl⟩
  have hS8 : 0 < S8 := by rw [hS8_def]; positivity
  have hD_nat : 3 * 9 ^ j ≤ 65 * 8 ^ j := hchk2.1.1.1
  have hQ_nat : 120 * 8 ^ j * 9 ^ j ≤ 1300 * (8 ^ j) ^ 2 + 3 * (9 ^ j) ^ 2 := hchk2.1.1.2
  have hD_cast : ((65 * 8 ^ j - 3 * 9 ^ j : ℕ) : ℝ) = 65 * S8 - 3 * S9 := by
    rw [Nat.cast_sub hD_nat, hS8_def, hS9_def]; simp
  have hQ_cast : ((1300 * (8 ^ j) ^ 2 + 3 * (9 ^ j) ^ 2 - 120 * 8 ^ j * 9 ^ j : ℕ) : ℝ) =
      1300 * S8 ^ 2 - 120 * S8 * S9 + 3 * S9 ^ 2 := by
    rw [Nat.cast_sub hQ_nat, hS8_def, hS9_def]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
  have hm_nat_r : (5 * 10000 : ℝ) * (455 * S8) ≤
      2 * (u : ℝ) * 910 * S8 + 5 * 10000 * ((6 + c : ℝ) * (65 * S8 - 3 * S9)) := by
    have h := (by exact_mod_cast hchk2.1.2 :
      (5 * 10000 : ℝ) * (455 * (8 ^ j : ℕ)) ≤ 2 * (u : ℝ) * 910 * (8 ^ j : ℕ) +
        5 * 10000 * ((6 + c : ℕ) * (65 * 8 ^ j - 3 * 9 ^ j : ℕ)))
    simpa [← hS8_def, hD_cast] using h
  have hm_r : (5 * 10000 : ℝ) * (455 * S8 - (6 + c : ℝ) * (65 * S8 - 3 * S9)) ≤
      2 * (u : ℝ) * 910 * S8 := by linarith
  have hq_nat_r : (25 * 10000 ^ 2 : ℝ) *
        (91 * (6 + c : ℝ) * (6 + c + 1) * (1300 * S8 ^ 2 - 120 * S8 * S9 + 3 * S9 ^ 2)) +
      20 * 10000 * (u : ℝ) * (455 * S8) * (27300 * S8) ≤
      4 * (u : ℝ) ^ 2 * (24843 * 1000 * S8 ^ 2) +
        25 * 10000 ^ 2 * (30 * ((6 + c : ℝ) * (65 * S8 - 3 * S9)) ^ 2) +
        20 * 10000 * (u : ℝ) * ((6 + c : ℝ) * (65 * S8 - 3 * S9)) * (27300 * S8) := by
    have h := (by exact_mod_cast hchk2.2 :
      (25 * 10000 ^ 2 : ℝ) * (91 * (6 + c : ℕ) * (6 + c + 1 : ℕ) *
          (1300 * (8 ^ j) ^ 2 + 3 * (9 ^ j) ^ 2 - 120 * 8 ^ j * 9 ^ j : ℕ)) +
        20 * 10000 * (u : ℝ) * (455 * (8 ^ j : ℕ)) * (27300 * (8 ^ j : ℕ)) ≤
      4 * (u : ℝ) ^ 2 * (24843000 * (8 ^ j : ℕ) ^ 2) +
        25 * 10000 ^ 2 * (30 * ((6 + c : ℕ) * (65 * 8 ^ j - 3 * 9 ^ j : ℕ)) ^ 2) +
        20 * 10000 * (u : ℝ) * ((6 + c : ℕ) * (65 * 8 ^ j - 3 * 9 ^ j : ℕ)) *
          (27300 * (8 ^ j : ℕ)))
    rw [show (24843000 : ℝ) = 24843 * 1000 by norm_num] at h
    simpa [← hS8_def, hD_cast, hQ_cast] using h
  have hq_r : (25 * 10000 ^ 2 : ℝ) * (91 * (6 + c : ℝ) * (6 + c + 1) *
        (1300 * S8 ^ 2 - 120 * S8 * S9 + 3 * S9 ^ 2) -
        30 * ((6 + c : ℝ) * (65 * S8 - 3 * S9)) ^ 2) +
      20 * 10000 * (u : ℝ) * (455 * S8 - (6 + c : ℝ) * (65 * S8 - 3 * S9)) * (27300 * S8) ≤
      4 * (u : ℝ) ^ 2 * (24843 * 1000 * S8 ^ 2) := by linarith
  let m : ℝ := (455 * S8 - (6 + c : ℝ) * (65 * S8 - 3 * S9)) / (910 * S8)
  let v : ℝ := (91 * (6 + c : ℝ) * (6 + c + 1) * (1300 * S8 ^ 2 - 120 * S8 * S9 + 3 * S9 ^ 2) -
      30 * ((6 + c : ℝ) * (65 * S8 - 3 * S9)) ^ 2) / (24843 * 1000 * S8 ^ 2)
  have hm_le : m ≤ 2 * (u : ℝ) / (5 * 10000) := by
    dsimp [m]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsq_le : m ^ 2 + v ≤ (2 * (u : ℝ) / (5 * 10000) - m) ^ 2 := by
    have hdiff_le : v + 4 * (u : ℝ) / (5 * 10000) * m ≤ 4 * (u : ℝ) ^ 2 / (25 * 10000 ^ 2) := by
      dsimp [v, m]; rw [← sub_nonneg]
      have heq_f : 4 * (u : ℝ) ^ 2 / (25 * 10000 ^ 2) -
          ((91 * (6 + c : ℝ) * (6 + c + 1) * (1300 * S8 ^ 2 - 120 * S8 * S9 + 3 * S9 ^ 2) -
            30 * ((6 + c : ℝ) * (65 * S8 - 3 * S9)) ^ 2) / (24843 * 1000 * S8 ^ 2) +
          4 * (u : ℝ) / (5 * 10000) *
            ((455 * S8 - (6 + c : ℝ) * (65 * S8 - 3 * S9)) / (910 * S8))) =
          (4 * (u : ℝ) ^ 2 * (24843 * 1000 * S8 ^ 2) -
            ((25 * 10000 ^ 2 : ℝ) * (91 * (6 + c : ℝ) * (6 + c + 1) *
              (1300 * S8 ^ 2 - 120 * S8 * S9 + 3 * S9 ^ 2) -
              30 * ((6 + c : ℝ) * (65 * S8 - 3 * S9)) ^ 2) +
            20 * 10000 * (u : ℝ) * (455 * S8 - (6 + c : ℝ) * (65 * S8 - 3 * S9)) *
              (27300 * S8))) / (25 * 10000 ^ 2 * (24843 * 1000 * S8 ^ 2)) := by
        field_simp [hS8.ne']; ring
      rw [heq_f]; exact div_nonneg (by linarith) (by positivity)
    linarith
  have hsqrt_le : Real.sqrt (m ^ 2 + v) ≤ 2 * (u : ℝ) / (5 * 10000) - m :=
    Real.sqrt_le_iff.mpr ⟨by linarith, hsq_le⟩
  have hn2 : 2 < infoN (gridState 4 c j) := by
    simp only [gridState, infoN_mkInfoState]; norm_num
  have hcs := (dualOptimalValue_le_oracleUpper hd hη0 hη1 (1 / 2) (gridState 4 c j)).trans
    (oracleUpper_le_of_cs hd hη1 hn2)
  obtain ⟨hm_val, hv_val⟩ := u4_moment_eval hc hS8 hS8_def hS9_def
  rw [hm_val, hv_val] at hcs
  have h52 : (1 / (2 * (1 - (4 / 5 : ℝ)))) = 5 / 2 := by norm_num
  rw [h52] at hcs
  change dualOptimalValue 20 (4 / 5) (1 / 2) (gridState 4 c j) ≤
    (5 / 2 : ℝ) * (m + Real.sqrt (m ^ 2 + v)) at hcs
  linarith

private lemma checkStep4One_spec {c j u : ℕ} (hu : u ≠ 25000) (h : checkStep4One c j u = true) :
    ((3 * 9 ^ j ≤ 65 * 8 ^ j ∧ 120 * 8 ^ j * 9 ^ j ≤ 1300 * (8 ^ j) ^ 2 + 3 * (9 ^ j) ^ 2) ∧
      50000 * (455 * 8 ^ j) ≤
      2 * u * 910 * 8 ^ j + 50000 * ((6 + c) * (65 * 8 ^ j - 3 * 9 ^ j))) ∧
    2500000000 * (91 * (6 + c) * (6 + c + 1) *
      (1300 * (8 ^ j) ^ 2 + 3 * (9 ^ j) ^ 2 - 120 * 8 ^ j * 9 ^ j)) +
      200000 * u * (455 * 8 ^ j) * (27300 * 8 ^ j) ≤
    4 * u ^ 2 * (24843000 * (8 ^ j) ^ 2) +
      2500000000 * (30 * ((6 + c) * (65 * 8 ^ j - 3 * 9 ^ j)) ^ 2) +
      200000 * u * ((6 + c) * (65 * 8 ^ j - 3 * 9 ^ j)) * (27300 * 8 ^ j) := by
  dsimp [checkStep4One] at h
  split_ifs at h with h1
  · exact absurd h1 hu
  · simpa only [Bool.and_eq_true, decide_eq_true_eq] using h

private lemma u4_sound_aux
    (hOk4 : allUpTo 5 (fun c ↦ allUpTo 11 (fun j ↦
      checkStep4One c j ((u4Tab.getD c []).getD j 25000))) = true) :
    ∀ c ≤ 4, ∀ j ≤ 10,
      dualOptimalValue 20 (4 / 5) (1 / 2) (gridState 4 c j) ≤
        ((u4Tab.getD c []).getD j 25000 : ℝ) / 10000 := by
  intro c hc j _hj
  have hchk := allUpTo_eq_true (allUpTo_eq_true hOk4 c (by omega)) j (by omega)
  generalize (u4Tab.getD c []).getD j 25000 = u at hchk ⊢
  by_cases hu : u = 25000
  · rw [hu]
    have h := dualOptimalValue_le (by norm_num : (0 : ℝ) < 20) (by norm_num : (0 : ℝ) ≤ 4 / 5)
      (by norm_num : (4 / 5 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1 / 2) (gridState 4 c j)
    norm_num at h ⊢; exact h
  · exact u4_cs_bound hc (checkStep4One_spec hu hchk)

private lemma u4_sound : ∀ c ≤ 4, ∀ j ≤ 10,
    dualOptimalValue 20 (4 / 5) (1 / 2) (gridState 4 c j) ≤
      ((u4Tab.getD c []).getD j 25000 : ℝ) / 10000 :=
  u4_sound_aux okU4

private lemma telBoundNat_eq (w : List ℕ) {n j : ℕ} (hj_lt : j < 10) (r : List ℕ)
    (hr : isNondecBounded r = true) :
    (r.getD (j + 1) 25000 : ℝ) / 10000 +
      (∑ m ∈ Finset.Ico (j + 1) 10, ((r.getD (m + 1) 25000 : ℝ) / 10000 -
        (r.getD m 25000 : ℝ) / 10000) * ((w.getD ((m - j) * n) 10000 : ℝ) / 10000)) +
      ((5 / 2 : ℝ) - (r.getD 10 25000 : ℝ) / 10000) *
        ((w.getD ((10 - j) * n) 10000 : ℝ) / 10000) =
      (telBoundNatAux w r n j : ℝ) / (10000 * 10000) := by
  simp only [isNondecBounded, Bool.and_eq_true, decide_eq_true_eq] at hr
  rw [telBoundNatAux, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]
  dsimp only [telDiffSumNatAux]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hsub_top : ((25000 - r.getD 10 25000 : ℕ) : ℝ) = 25000 - (r.getD 10 25000 : ℝ) := by
    rw [Nat.cast_sub hr.2, Nat.cast_ofNat]
  have hsum_d : ((sumUpTo 10 fun m ↦
      if j < m then (r.getD (m + 1) 25000 - r.getD m 25000) * w.getD ((m - j) * n) 10000
      else 0 : ℕ) : ℝ) = ∑ m ∈ Finset.Ico (j + 1) 10,
      ((r.getD (m + 1) 25000 : ℝ) - (r.getD m 25000 : ℝ)) *
        (w.getD ((m - j) * n) 10000 : ℝ) := by
    rw [sumUpTo_eq_finset]
    rw [show Finset.range 10 = Finset.Ico 0 (j + 1) ∪ Finset.Ico (j + 1) 10 by
      rw [Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) hj_lt]]
    rw [Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
    have hzero : ∑ m ∈ Finset.Ico 0 (j + 1),
        ((if j < m then (r.getD (m + 1) 25000 - r.getD m 25000) *
          w.getD ((m - j) * n) 10000 else 0 : ℕ) : ℝ) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by have := (Finset.mem_Ico.mp hm).2; omega)),
          Nat.cast_zero]
    rw [hzero, zero_add]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (by have := (Finset.mem_Ico.mp hm).1; omega)),
      Nat.cast_mul]
    congr 1; exact_mod_cast Nat.cast_sub
      (of_decide_eq_true (allUpTo_eq_true hr.1.2 m (Finset.mem_Ico.mp hm).2))
  have h1 : (r.getD (j + 1) 25000 : ℝ) / 10000 =
      (r.getD (j + 1) 25000 : ℝ) * 10000 / (10000 * 10000) :=
    (mul_div_mul_right _ _ (by norm_num : (10000 : ℝ) ≠ 0)).symm
  have h2 : (∑ m ∈ Finset.Ico (j + 1) 10, ((r.getD (m + 1) 25000 : ℝ) / 10000 -
        (r.getD m 25000 : ℝ) / 10000) * ((w.getD ((m - j) * n) 10000 : ℝ) / 10000)) =
      (∑ m ∈ Finset.Ico (j + 1) 10,
        ((r.getD (m + 1) 25000 : ℝ) - (r.getD m 25000 : ℝ)) *
          (w.getD ((m - j) * n) 10000 : ℝ)) / (10000 * 10000) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← sub_div, div_mul_div_comm]
  have h3 : ((5 / 2 : ℝ) - (r.getD 10 25000 : ℝ) / 10000) *
        ((w.getD ((10 - j) * n) 10000 : ℝ) / 10000) =
      (25000 - (r.getD 10 25000 : ℝ)) * (w.getD ((10 - j) * n) 10000 : ℝ) / (10000 * 10000) := by
    rw [show (5 / 2 : ℝ) - (r.getD 10 25000 : ℝ) / 10000 =
          (25000 - (r.getD 10 25000 : ℝ)) / 10000 by ring, div_mul_div_comm]
  rw [hsub_top, hsum_d, add_div, add_div]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3

private lemma telBound_sound_all {s : InfoState} {n j : ℕ} (hn : infoN s = n) (hn_bd : n ≤ 13)
    (hj : j ≤ 10) (hg0 : infoGamma s = gridGamma j) {uNext : List (List ℕ)} {c : ℕ}
    (hNext_mono : isNondecBounded (uNext.getD (c + 1) []) = true)
    (hNext_mono0 : isNondecBounded (uNext.getD c []) = true)
    (hC : ∀ k, j < k → k ≤ 10 →
      dualOptimalValue 20 (4 / 5) (1 / 2)
        (mkInfoState (infoAlpha s + 1) (infoBeta s) (infoN s + 1) (gridGamma k)
          (add_pos (infoAlpha_pos s) one_pos) (infoBeta_pos s)
          (add_pos (infoN_pos s) one_pos) (by dsimp [gridGamma]; positivity)) ≤
        ((uNext.getD (c + 1) []).getD k 25000 : ℝ) / 10000)
    (hI : ∀ k, j < k → k ≤ 10 →
      dualOptimalValue 20 (4 / 5) (1 / 2)
        (mkInfoState (infoAlpha s) (infoBeta s + 1) (infoN s + 1) (gridGamma k)
          (infoAlpha_pos s) (add_pos (infoBeta_pos s) one_pos)
          (add_pos (infoN_pos s) one_pos) (by dsimp [gridGamma]; positivity)) ≤
        ((uNext.getD c []).getD k 25000 : ℝ) / 10000) :
    dualExpectNext s (dualOptimalValue 20 (4 / 5) (1 / 2)) ≤
      ((infoAlpha s * (telBoundNat (uNext.getD (c + 1) []) n j : ℝ) +
        infoBeta s * (telBoundNat (uNext.getD c []) n j : ℝ)) /
        ((infoAlpha s + infoBeta s) * 10000 * 10000)) := by
  have hd : (0 : ℝ) < 20 := by norm_num
  have hη0 : (0 : ℝ) ≤ 4 / 5 := by norm_num
  have hη1 : (4 / 5 : ℝ) < 1 := by norm_num
  rcases eq_or_lt_of_le hj with rfl | hj_lt
  · have hUb : ∃ C, ∀ x, |dualOptimalValue 20 (4 / 5) (1 / 2) x| ≤ C :=
      ⟨5 / 2, fun x ↦ by
        rw [abs_of_nonneg (dualOptimalValue_nonneg hd hη0 hη1 (1 / 2) x)]
        have h := dualOptimalValue_le hd hη0 hη1 (by norm_num : (0 : ℝ) ≤ 1 / 2) x
        norm_num at h; exact h⟩
    have h52 : dualExpectNext s (dualOptimalValue 20 (4 / 5) (1 / 2)) ≤ 5 / 2 := by
      rw [dualExpectNext_eq_integral_pomdpContinueKernel
        (measurable_dualOptimalValue 20 (4 / 5) (1 / 2)) hUb s]
      calc ∫ x, dualOptimalValue 20 (4 / 5) (1 / 2) x ∂pomdpContinueKernel s
          ≤ ∫ _ : InfoState, (5 / 2 : ℝ) ∂pomdpContinueKernel s :=
            integral_mono (Integrable.of_bound
              ((measurable_dualOptimalValue 20 (4 / 5) (1 / 2)).aestronglyMeasurable :
                AEStronglyMeasurable _ (pomdpContinueKernel s)) (5 / 2)
              (ae_of_all _ fun x ↦ by
                have h1 := dualOptimalValue_nonneg hd hη0 hη1 (1 / 2) x
                have h2 := dualOptimalValue_le hd hη0 hη1 (by norm_num : (0 : ℝ) ≤ 1 / 2) x
                norm_num at h2; rw [Real.norm_eq_abs, abs_of_nonneg h1]; exact h2))
              (integrable_const _) (fun x ↦ by
                have h2 := dualOptimalValue_le hd hη0 hη1 (by norm_num : (0 : ℝ) ≤ 1 / 2) x
                norm_num at h2; exact h2)
        _ = 5 / 2 := by simp
    have htel10 : telBoundNat (uNext.getD (c + 1) []) n 10 = 25000 * 10000 ∧
        telBoundNat (uNext.getD c []) n 10 = 25000 * 10000 := by
      simp [telBoundNat, telBoundNatAux]
    have h25 : ((25000 * 10000 : ℕ) : ℝ) = (5 / 2 : ℝ) * (10000 * 10000) := by norm_num
    rw [htel10.1, htel10.2, h25]
    refine h52.trans_eq ?_
    have ha_pos := infoAlpha_pos s; have hb_pos := infoBeta_pos s
    have hab : (infoAlpha s + infoBeta s) * 10000 * 10000 ≠ 0 := by positivity
    rw [show infoAlpha s * ((5 / 2 : ℝ) * (10000 * 10000)) +
          infoBeta s * ((5 / 2 : ℝ) * (10000 * 10000)) =
        (5 / 2 : ℝ) * ((infoAlpha s + infoBeta s) * 10000 * 10000) by ring,
      mul_div_cancel_right₀ _ hab]
  have hw : ∀ m, j < m → m ≤ 10 →
      (infoGamma s / gridGamma m) ^ infoN s ≤ (pHiList.getD ((m - j) * n) 10000 : ℝ) / 10000 := by
    intro m hm1 hm2
    have heq : infoGamma s / gridGamma m = (8 / 9 : ℝ) ^ (m - j) := by
      rw [hg0]; dsimp [gridGamma]
      have hpow : (9 / 8 : ℝ) ^ m = (9 / 8 : ℝ) ^ j * (9 / 8 : ℝ) ^ (m - j) := by
        rw [← pow_add, add_tsub_cancel_of_le hm1.le]
      calc 12 * (9 / 8 : ℝ) ^ j / (12 * (9 / 8 : ℝ) ^ m)
          = ((9 / 8 : ℝ) ^ (m - j))⁻¹ := by rw [hpow]; field_simp
        _ = (8 / 9 : ℝ) ^ (m - j) := by rw [← inv_pow, inv_div]
    rw [heq, hn, ← Real.rpow_natCast (8 / 9 : ℝ) (m - j),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8 / 9), ← Nat.cast_mul, Real.rpow_natCast]
    exact pHi_ge (Nat.mul_le_mul ((Nat.sub_le m j).trans hm2) hn_bd)
  have hmono_row : ∀ {r : List ℕ}, isNondecBounded r = true →
      (∀ k, j < k → k < 10 → (r.getD k 25000 : ℝ) / 10000 ≤ (r.getD (k + 1) 25000 : ℝ) / 10000) ∧
      (r.getD 10 25000 : ℝ) / 10000 ≤ 5 / 2 := by
    intro r hr; simp only [isNondecBounded, Bool.and_eq_true, decide_eq_true_eq] at hr
    refine ⟨fun k _ hk2 ↦ div_le_div_of_nonneg_right
      (by exact_mod_cast of_decide_eq_true (allUpTo_eq_true hr.1.2 k hk2)) (by norm_num), ?_⟩
    have : (r.getD 10 25000 : ℝ) ≤ 25000 := by exact_mod_cast hr.2
    linarith
  obtain ⟨hCm, hCt⟩ := hmono_row hNext_mono
  obtain ⟨hIm, hIt⟩ := hmono_row hNext_mono0
  have htel := dualExpectNext_le_telescoping (measurable_dualOptimalValue 20 (4 / 5) (1 / 2))
    (fun x ↦ ⟨dualOptimalValue_nonneg hd hη0 hη1 (1 / 2) x, by
      have h := dualOptimalValue_le hd hη0 hη1 (by norm_num : (0 : ℝ) ≤ 1 / 2) x
      norm_num at h; exact h⟩)
    (fun x y h1 h2 h3 h4 ↦ monotone_dualOptimalValue_gamma hd hη0 hη1 (1 / 2) h1 h2 h3 h4)
    hj_lt hg0.symm (fun k _ _ ↦ by
      dsimp [gridGamma]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
        (by norm_num))
    hw hC hCm hCt hI hIm hIt
  rw [telBoundNat_eq pHiList hj_lt _ hNext_mono, telBoundNat_eq pHiList hj_lt _ hNext_mono0] at htel
  refine htel.trans_eq ?_
  simp only [telBoundNat, div_mul_div_comm, ← add_div, mul_assoc]

private lemma dpStep_sound (t : ℕ) (ht1 : 1 ≤ t) (ht3 : t ≤ 3) (uNext uCur : List (List ℕ))
    (hNext : ∀ c ≤ t + 1, ∀ j ≤ 10,
      dualOptimalValue 20 (4 / 5) (1 / 2) (gridState (t + 1) c j) ≤
        ((uNext.getD c []).getD j 25000 : ℝ) / 10000)
    (hMono : allUpTo (t + 2) (fun c ↦ isNondecBounded (uNext.getD c [])) = true)
    (hCheck : allUpTo (t + 1) (fun c ↦ allUpTo 11 (fun j ↦
      checkStepOne t c j uNext ((uCur.getD c []).getD j 25000))) = true) :
    ∀ c ≤ t, ∀ j ≤ 10,
      dualOptimalValue 20 (4 / 5) (1 / 2) (gridState t c j) ≤
        ((uCur.getD c []).getD j 25000 : ℝ) / 10000 := by
  intro c hc j hj
  have hd : (0 : ℝ) < 20 := by norm_num
  have hη0 : (0 : ℝ) ≤ 4 / 5 := by norm_num
  have hη1 : (4 / 5 : ℝ) < 1 := by norm_num
  let u := (uCur.getD c []).getD j 25000
  let s := gridState t c j
  let n := 10 + t; let a := 6 + c; let b := 4 + (t - c)
  have ha_eq : infoAlpha s = a := by simp [s, gridState, a]
  have hb_eq : infoBeta s = b := by simp [s, gridState, b]
  have hn_eq : infoN s = n := by simp [s, gridState, n]
  have hg_eq : infoGamma s = gridGamma j := by simp [s, gridState]
  have htel := telBound_sound_all hn_eq (by omega) hj hg_eq
    (allUpTo_eq_true hMono (c + 1) (by omega)) (allUpTo_eq_true hMono c (by omega))
    (fun k _ hk2 ↦ by
      have hst : mkInfoState (infoAlpha s + 1) (infoBeta s) (infoN s + 1) (gridGamma k)
          (add_pos (infoAlpha_pos s) one_pos) (infoBeta_pos s)
          (add_pos (infoN_pos s) one_pos) _ = gridState (t + 1) (c + 1) k :=
        infoState_eq_exact
          (by change infoAlpha s + 1 = ↑(6 + (c + 1)); rw [ha_eq]; dsimp only [a]; norm_cast)
          (by
            change infoBeta s = ↑(4 + (t + 1 - (c + 1)))
            rw [hb_eq]; dsimp only [b]; norm_cast; omega)
          (by change infoN s + 1 = ↑(10 + (t + 1)); rw [hn_eq]; dsimp only [n]; norm_cast)
          rfl
      rw [hst]; exact hNext (c + 1) (by omega) k hk2)
    (fun k _ hk2 ↦ by
      have hst : mkInfoState (infoAlpha s) (infoBeta s + 1) (infoN s + 1) (gridGamma k)
          (infoAlpha_pos s) (add_pos (infoBeta_pos s) one_pos)
          (add_pos (infoN_pos s) one_pos) _ = gridState (t + 1) c k :=
        infoState_eq_exact
          (by change infoAlpha s = ↑(6 + c); rw [ha_eq])
          (by
            change infoBeta s + 1 = ↑(4 + (t + 1 - c))
            rw [hb_eq]; dsimp only [b]; norm_cast; omega)
          (by change infoN s + 1 = ↑(10 + (t + 1)); rw [hn_eq]; dsimp only [n]; norm_cast)
          rfl
      rw [hst]; exact hNext c (by omega) k hk2)
  rw [ha_eq, hb_eq] at htel
  have hesp_lo := expectScorePost_grid_lo (a := a) (b := b) (n := n) (j := j)
    (by omega) (by omega) ha_eq hb_eq hn_eq hg_eq
  have hchk :=
    of_decide_eq_true (allUpTo_eq_true (allUpTo_eq_true hCheck c (by omega)) j (by omega))
  let tC : ℝ := (telBoundNat (uNext.getD (c + 1) []) n j : ℝ)
  let tI : ℝ := (telBoundNat (uNext.getD c []) n j : ℝ)
  let decR : ℝ := ((5 * (n - 1) * 8 ^ j - 3 * 9 ^ j : ℕ) : ℝ)
  let dN : ℝ := ((n - 1 : ℕ) : ℝ)
  have hchk_r : (5 * (a + b : ℝ) * dN * 8 ^ j * 10000 * 10000 +
      8 * dN * 8 ^ j * (a * tC + b * tI)) ≤
      10 * (a + b : ℝ) * dN * 8 ^ j * 10000 * u +
        2 * a * decR * 10000 * 10000 := by
    have hnat : ((5 * (a + b) * (n - 1) * 8 ^ j * 10000 * 10000 +
        8 * (n - 1) * 8 ^ j * (a * telBoundNat (uNext.getD (c + 1) []) n j +
          b * telBoundNat (uNext.getD c []) n j) : ℕ) : ℝ) ≤
        ((10 * (a + b) * (n - 1) * 8 ^ j * 10000 * u +
          2 * a * (5 * (n - 1) * 8 ^ j - 3 * 9 ^ j) * 10000 * 10000 : ℕ) : ℝ) := by
      exact_mod_cast hchk
    simpa [dN, decR, tC, tI, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hnat
  rw [dualOptimalValue_eq_dualBellmanFun hd hη0 hη1 (1 / 2) s, dualBellmanFun_def]
  refine max_le ?_ (by positivity)
  have h1 : (1 / 2 - (a : ℝ) / (a + b) * decR / (5 * dN * 8 ^ j)) +
      (4 / 5) * ((a * tC + b * tI) / ((a + b) * 10000 * 10000)) ≤ (u : ℝ) / 10000 := by
    rw [← sub_nonneg]
    have hab : (a : ℝ) + b ≠ 0 := by positivity
    have hdN : dN ≠ 0 := by dsimp [dN]; exact_mod_cast (by omega : n - 1 ≠ 0)
    have heq_f : (u : ℝ) / 10000 - ((1 / 2 - (a : ℝ) / (a + b) * decR / (5 * dN * 8 ^ j)) +
        (4 / 5) * ((a * tC + b * tI) / ((a + b) * 10000 * 10000))) =
        (10 * (a + b : ℝ) * dN * 8 ^ j * 10000 * u + 2 * a * decR * 10000 * 10000 -
          (5 * (a + b : ℝ) * dN * 8 ^ j * 10000 * 10000 + 8 * dN * 8 ^ j * (a * tC + b * tI))) /
          (10 * (a + b : ℝ) * dN * 8 ^ j * 10000 * 10000) := by
      field_simp [hab, hdN]; ring
    rw [heq_f]; exact div_nonneg (by linarith) (by positivity)
  linarith

private lemma u1_sound : ∀ c ≤ 1, ∀ j ≤ 10,
    dualOptimalValue 20 (4 / 5) (1 / 2) (gridState 1 c j) ≤
      ((u1Tab.getD c []).getD j 25000 : ℝ) / 10000 :=
  dpStep_sound 1 (by omega) (by omega) u2Tab u1Tab
    (dpStep_sound 2 (by omega) (by omega) u3Tab u2Tab
      (dpStep_sound 3 (by omega) (by omega) u4Tab u3Tab u4_sound okU4Mono okU3)
      okU3Mono okU2)
    okU2Mono okU1

/-- Exact Bellman continuation value at $s_2 = (6, 4, 10, 12)$ strictly exceeds $2.5$. -/
theorem continuationOp_optimalValue_stateS2_gt :
    (5 : ℝ) / 2 < continuationOp 20 (4 / 5) (optimalValue 20 (4 / 5) (1 / 2)) stateS2 := by
  have hd : (0 : ℝ) < 20 := by norm_num
  have hη0 : (0 : ℝ) ≤ 4 / 5 := by norm_num
  have hη1 : (4 / 5 : ℝ) < 1 := by norm_num
  have htel := telBound_sound_all (s := stateS2) (n := 10) (by rw [infoN_stateS2]; norm_num)
    (by omega) (by omega : 0 ≤ 10) (by rw [infoGamma_stateS2]; dsimp [gridGamma]; norm_num)
    (allUpTo_eq_true okU1Mono 1 (by omega)) (allUpTo_eq_true okU1Mono 0 (by omega))
    (fun k _ hk2 ↦ by
      have hst : mkInfoState (infoAlpha stateS2 + 1) (infoBeta stateS2) (infoN stateS2 + 1)
          (gridGamma k) (add_pos (infoAlpha_pos stateS2) one_pos) (infoBeta_pos stateS2)
          (add_pos (infoN_pos stateS2) one_pos) _ = gridState 1 1 k :=
        infoState_eq_exact
          (by simp only [infoAlpha_mkInfoState, infoAlpha_stateS2, gridState]; norm_num)
          (by simp only [infoBeta_mkInfoState, infoBeta_stateS2, gridState]; norm_num)
          (by simp only [infoN_mkInfoState, infoN_stateS2, gridState]; norm_num)
          rfl
      rw [hst]; exact u1_sound 1 (by omega) k hk2)
    (fun k _ hk2 ↦ by
      have hst : mkInfoState (infoAlpha stateS2) (infoBeta stateS2 + 1) (infoN stateS2 + 1)
          (gridGamma k) (infoAlpha_pos stateS2) (add_pos (infoBeta_pos stateS2) one_pos)
          (add_pos (infoN_pos stateS2) one_pos) _ = gridState 1 0 k :=
        infoState_eq_exact
          (by simp only [infoAlpha_mkInfoState, infoAlpha_stateS2, gridState]; norm_num)
          (by simp only [infoBeta_mkInfoState, infoBeta_stateS2, gridState]; norm_num)
          (by simp only [infoN_mkInfoState, infoN_stateS2, gridState]; norm_num)
          rfl
      rw [hst]; exact u1_sound 0 (by omega) k hk2)
  rw [infoAlpha_stateS2, infoBeta_stateS2] at htel
  have hdec := expectResponseDecay_ge_one_sub hd (by norm_num : (1 : ℝ) < 10)
    (by norm_num : (0 : ℝ) < 12)
  have hesp : (14 : ℝ) / 25 ≤ expectScorePost 20 6 4 10 12 := by
    rw [expectScorePost_def]; norm_num at hdec ⊢; linarith
  have hok_r : (5 * 10 * 9 * 10000 * 10000 +
      8 * 9 * (6 * (telBoundNat (u1Tab.getD 1 []) 10 0 : ℝ) +
        4 * (telBoundNat (u1Tab.getD 0 []) 10 0 : ℝ))) <
      2 * 6 * (5 * 9 * 8 ^ 0 - 3 * 9 ^ 0 : ℕ) * 10000 * 10000 := by exact_mod_cast ok0
  norm_num at hok_r htel
  have hdual_neg : (1 / 2 - expectScorePost 20 (infoAlpha stateS2) (infoBeta stateS2)
      (infoN stateS2) (infoGamma stateS2)) +
      (4 / 5) * dualExpectNext stateS2 (dualOptimalValue 20 (4 / 5) (1 / 2)) < 0 := by
    rw [infoAlpha_stateS2, infoBeta_stateS2, infoN_stateS2, infoGamma_stateS2]; linarith
  have hcont := (continuationOp_gt_iff_dual_neg hd hη0 hη1 (1 / 2) stateS2).mpr hdual_neg
  linarith

/-- Exact optimal Bellman value at $s_2 = (6, 4, 10, 12)$ is $2.5$. -/
theorem optimalValue_stateS2_eq : optimalValue 20 (4 / 5) (1 / 2) stateS2 = 5 / 2 :=
  (optimalDecision_eq_false_iff_optimalValue_eq (by norm_num) (by norm_num) (by norm_num)
    (1 / 2) stateS2).mp ((optimalDecision_eq_false_iff _ _ _ _).mpr
      (by norm_num; exact continuationOp_optimalValue_stateS2_gt.le)) |>.trans (by norm_num)

/-- Exact optimal Bellman decision at $s_2 = (6, 4, 10, 12)$ is to stop (`false`). -/
theorem optimalDecision_stateS2_stop : optimalDecision 20 (4 / 5) (1 / 2) stateS2 = false :=
  (optimalDecision_eq_false_iff _ _ _ _).mpr
    (by norm_num; exact continuationOp_optimalValue_stateS2_gt.le)

/-- Exact Bellman continuation value at $s_1 = (8, 2, 10, 12)$ strictly exceeds $2.5$. -/
theorem continuationOp_optimalValue_stateS1_gt :
    (5 : ℝ) / 2 < continuationOp 20 (4 / 5) (optimalValue 20 (4 / 5) (1 / 2)) stateS1 :=
  continuationOp_optimalValue_stateS2_gt.trans_le
    (continuationOp_optimalValue_mono_alpha_beta (by norm_num) (by norm_num) (by norm_num) (1 / 2)
      (by rw [infoAlpha_stateS2, infoAlpha_stateS1]; norm_num)
      (by rw [infoBeta_stateS1, infoBeta_stateS2]; norm_num)
      (by rw [infoN_stateS2, infoN_stateS1]) (by rw [infoGamma_stateS1, infoGamma_stateS2]))

/-- Exact optimal Bellman value at $s_1 = (8, 2, 10, 12)$ is $2.5$. -/
theorem optimalValue_stateS1_eq : optimalValue 20 (4 / 5) (1 / 2) stateS1 = 5 / 2 :=
  (optimalDecision_eq_false_iff_optimalValue_eq (by norm_num) (by norm_num) (by norm_num)
    (1 / 2) stateS1).mp ((optimalDecision_eq_false_iff _ _ _ _).mpr
      (by norm_num; exact continuationOp_optimalValue_stateS1_gt.le)) |>.trans (by norm_num)

/-- Exact optimal Bellman decision at $s_1 = (8, 2, 10, 12)$ is to stop (`false`). -/
theorem optimalDecision_stateS1_stop : optimalDecision 20 (4 / 5) (1 / 2) stateS1 = false :=
  (optimalDecision_eq_false_iff _ _ _ _).mpr
    (by norm_num; exact continuationOp_optimalValue_stateS1_gt.le)

private lemma exp_neg_50_div_3_lt : Real.exp (-(50 / 3 : ℝ)) < 1 / 100 := by
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 50 / 3 by norm_num) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
  rw [Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)

/-- Tight rational bounds for the plug-in point-estimate mastery score at $s_1 = (8, 2, 10, 12)$,
showing $\mathbb{E}_{\hat{\theta}, \hat{\lambda}}[Z] \approx 0.752 \ne 0.7$. -/
theorem expectScoreParam_stateS1_bounds :
    751 / 1000 < expectScoreParam 20 (8 / 10) (10 / 12) ∧
      expectScoreParam 20 (8 / 10) (10 / 12) < 753 / 1000 := by
  rw [expectScoreParam_def, show -(10 / 12 : ℝ) * 20 = -(50 / 3) by norm_num,
    show (10 / 12 : ℝ) * 20 = 50 / 3 by norm_num]
  have hpos : 0 < Real.exp (-(50 / 3 : ℝ)) := Real.exp_pos _
  have hlt := exp_neg_50_div_3_lt
  constructor <;> linarith

/-- Tight rational bounds for the plug-in point-estimate mastery score at $s_2 = (6, 4, 10, 12)$,
showing $\mathbb{E}_{\hat{\theta}, \hat{\lambda}}[Z] \approx 0.564 \ne 0.6$. -/
theorem expectScoreParam_stateS2_bounds :
    563 / 1000 < expectScoreParam 20 (6 / 10) (10 / 12) ∧
      expectScoreParam 20 (6 / 10) (10 / 12) < 565 / 1000 := by
  rw [expectScoreParam_def, show -(10 / 12 : ℝ) * 20 = -(50 / 3) by norm_num,
    show (10 / 12 : ℝ) * 20 = 50 / 3 by norm_num]
  have hpos : 0 < Real.exp (-(50 / 3 : ℝ)) := Real.exp_pos _
  have hlt := exp_neg_50_div_3_lt
  constructor <;> linarith

/-- Combined refutation of the Section 4.3 (`paper.tex:303-305`) affine ansatz and
stopping claims at $s_1 = (8, 2, 10, 12)$ and $s_2 = (6, 4, 10, 12)$ for $d = 20$, $\eta = 0.8$,
and $\xi = 0.5$: neither the affine ansatz nor its continuation integral equals $2.35$ or $2.5$,
$V(s_1) = V(s_2)$ contradicts $V(s_1) > V(s_2)$, and under the exact Bellman optimality
equation both $s_2$ and $s_1$ attain value $5 / 2$ and stop (`optimalDecision = false`). -/
theorem section43_stopping_claim_refuted :
    paperLinearAnsatz stateS2 ≠ 235 / 100 ∧
      paperLinearAnsatz stateS1 ≠ 5 / 2 ∧
      ¬ (paperLinearAnsatz stateS2 < paperLinearAnsatz stateS1) ∧
      continuationFun 20 (4 / 5) paperLinearAnsatz stateS2 < 0 ∧
      continuationFun 20 (4 / 5) paperLinearAnsatz stateS1 < 0 ∧
      optimalValue 20 (4 / 5) (1 / 2) stateS2 = 5 / 2 ∧
      optimalValue 20 (4 / 5) (1 / 2) stateS1 = 5 / 2 ∧
      optimalDecision 20 (4 / 5) (1 / 2) stateS2 = false ∧
      optimalDecision 20 (4 / 5) (1 / 2) stateS1 = false := by
  refine ⟨?_, ?_, ?_,
    continuationFun_paperLinearAnsatz_stateS2_neg,
    continuationFun_paperLinearAnsatz_stateS1_neg,
    optimalValue_stateS2_eq, optimalValue_stateS1_eq,
    optimalDecision_stateS2_stop, optimalDecision_stateS1_stop⟩
  · rw [paperLinearAnsatz_stateS2]; norm_num
  · rw [paperLinearAnsatz_stateS1]; norm_num
  · rw [paperLinearAnsatz_s1_eq_s2]; exact lt_irrefl _

/-- Non-vacuity witness for the standing BAMA POMDP hypotheses (`0 < d`, `0 ≤ η < 1`,
`0 < ξ < 1`), jointly witnessing the prior probability measure, the Markov continuation kernel,
the contracting Bellman operator fixed point, and both optimal actions (`true` at `stateUnc`,
`false` at `stateS2` and `stateS1`). -/
theorem standingHypotheses_nonvacuous :
    ∃ (d : ℝ) (η : ℝ≥0) (ξ : ℝ), 0 < d ∧ (η : ℝ) < 1 ∧ 0 < ξ ∧ ξ < 1 ∧
      IsProbabilityMeasure (priorMeasure (infoAlpha stateS1) (infoBeta stateS1)
        (infoN stateS1) (infoGamma stateS1)) ∧
      IsMarkovKernel pomdpContinueKernel ∧
      ContractingWith η (bellmanOp d η ξ) ∧
      bellmanOp d η ξ (optimalValue d η ξ) = optimalValue d η ξ ∧
      optimalDecision d η ξ stateUnc = true ∧
      optimalDecision d η ξ stateS2 = false ∧
      optimalDecision d η ξ stateS1 = false := by
  refine ⟨20, ⟨4 / 5, by norm_num⟩, 1 / 2, by norm_num, show (4 / 5 : ℝ) < 1 by norm_num,
    by norm_num, by norm_num,
    isProbabilityMeasure_priorMeasure (infoAlpha_pos stateS1) (infoBeta_pos stateS1)
      (infoN_pos stateS1) (infoGamma_pos stateS1),
    inferInstance,
    contractingWith_bellmanOp (by norm_num) (show (0 : ℝ) ≤ 4 / 5 by norm_num)
      (show (4 / 5 : ℝ) < 1 by norm_num) (1 / 2),
    bellmanOp_optimalValue (by norm_num) (show (0 : ℝ) ≤ 4 / 5 by norm_num)
      (show (4 / 5 : ℝ) < 1 by norm_num) (1 / 2),
    uncertainty_separation_witness.2.2.2,
    optimalDecision_stateS2_stop,
    optimalDecision_stateS1_stop⟩

end ExactStoppingDecisions

end Papers.arxiv_2103_03766
