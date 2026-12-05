module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyuan Wei, Bin Gu, Heng Huang, "An
   Accelerated Variance-Reduced Conditional Gradient Sliding Algorithm for First-order and
   Zeroth-order Optimization", arXiv:2109.08858 (v1), https://arxiv.org/abs/2109.08858. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08858.StronglyConvexOracleCalls

/-!
# Strongly Convex ARCS: Parameterized Complexity Core (`Corollary 8`)

Formalizes the parameterized stopping-epoch selection lemma `sc_coro5_core` and supporting
logarithmic/exponential inversion lemmas used to derive the first-order and zeroth-order oracle
complexity bounds of `Corollary 8` (`main.tex:446-469`) from `arXiv:2109.08858v1` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2109_08858.scObjBound`, `Papers.arxiv_2109_08858.scObjBound_def`:
  unified strongly convex three-regime suboptimality envelope.
* `Papers.arxiv_2109_08858.sc_coro5_core`:
  existence of stopping epoch `S ≥ 1` achieving `scObjBound ≤ δ` together with warm-up, large-`n`,
  and small-`n` gradient and linear-minimization oracle call bounds.

## Source correspondence

* `main.tex:446-469` (`Corollary 8`): `scObjBound`, `sc_coro5_core`.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_08858

open MeasureTheory NumericalAnalysis Optimization Set TauCeti
open scoped ENNReal RealInnerProductSpace

section Helpers

private lemma sq_le_two_mul_two_pow (m : ℕ) : m ^ 2 ≤ 2 * 2 ^ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases le_or_gt m 3 with hle | hgt
    · interval_cases m <;> norm_num
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m by omega)
      rw [add_comm 1 k]; have hk : 3 ≤ k := by omega
      calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
        _ ≤ 2 * (2 * 2 ^ k) := Nat.mul_le_mul_left 2 (ih k (by omega))
        _ = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have hexp := Real.sum_le_exp_of_nonneg zero_le_one 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp
  norm_num at hexp
  simpa [Real.log_exp] using Real.log_lt_log (by norm_num) (by linarith : (2 : ℝ) < Real.exp 1)

private lemma two_lt_three_mul_log_two : 2 < 3 * Real.log 2 := by
  have hexp1 := Real.exp_bound' zero_le_one le_rfl (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp1
  norm_num at hexp1
  have h2 : Real.exp 2 < (2 : ℝ) ^ 3 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  have hlog := Real.log_lt_log (Real.exp_pos 2) h2
  rw [Real.log_exp, Real.log_pow] at hlog; simpa using hlog

private lemma log_le_half_self {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have hmul : Real.log x = Real.log 2 + Real.log (x / 2) := by
    rw [← Real.log_mul (by norm_num) (by positivity), mul_div_cancel₀ _ (by norm_num)]
  linarith [log_two_lt_one, Real.log_le_sub_one_of_pos (by positivity : 0 < x / 2)]

private lemma epochThreshold_le_log {n : ℕ} (hn : 0 < n) :
    (epochThreshold n : ℝ) ≤ Real.log n / Real.log 2 + 1 := by
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hlog : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow
  have := (le_div_iff₀ (Real.log_pos one_lt_two)).2 hlog
  rw [epochThreshold_def]; push_cast; linarith

private lemma one_add_mul_add_sq_le_pow {r : ℝ} (hr0 : 0 ≤ r) (k : ℕ) :
    1 + (k : ℝ) * r + (k : ℝ) * ((k : ℝ) - 1) / 2 * r ^ 2 ≤ (1 + r) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + r)
    rw [← pow_succ] at hstep
    have hdiff : (1 + (k : ℝ) * r + (k : ℝ) * ((k : ℝ) - 1) / 2 * r ^ 2) * (1 + r) -
        (1 + ((k + 1 : ℕ) : ℝ) * r + ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2 *
          r ^ 2) = (k : ℝ) * ((k : ℝ) - 1) / 2 * r ^ 3 := by push_cast; ring
    have hnn : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * r ^ 3 := by
      rcases k with _ | k
      · simp
      · have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
        positivity
    linarith

private lemma sq_mul_sq_div_four_le_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ) :
    (k : ℝ) ^ 2 * r ^ 2 / 4 ≤ (1 + r) ^ k := by
  have hquad := one_add_mul_add_sq_le_pow hr0 k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rcases eq_or_lt_of_le (show 1 ≤ k from hk) with rfl | hk2
    · have : r ^ 2 ≤ r := by nlinarith
      norm_num at hquad ⊢; nlinarith
    · have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hk_half : (k : ℝ) ^ 2 / 4 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hk_half (sq_nonneg r)
      have h1 : 0 ≤ (k : ℝ) * r := by positivity
      linarith

private lemma five_fourths_pow_ge_sq_div_thirty_two (k : ℕ) :
    (k : ℝ) ^ 2 / 32 ≤ (5 / 4 : ℝ) ^ k := by
  have hquad := one_add_mul_add_sq_le_pow (r := 1 / 4) (by norm_num) k
  rw [show (1 + 1 / 4 : ℝ) = 5 / 4 by norm_num] at hquad
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hlin : (k : ℝ) ^ 2 / 32 ≤ 1 + (k : ℝ) * (1 / 4) +
        (k : ℝ) * ((k : ℝ) - 1) / 2 * (1 / 4 : ℝ) ^ 2 := by
      have : 0 ≤ 32 + 7 * (k : ℝ) := by linarith
      linarith [show 1 + (k : ℝ) * (1 / 4) + (k : ℝ) * ((k : ℝ) - 1) / 2 * (1 / 4 : ℝ) ^ 2 -
        (k : ℝ) ^ 2 / 32 = (32 + 7 * (k : ℝ)) / 32 by ring]
    exact hlin.trans hquad

private lemma one_fifth_le_log_five_fourths : (1 / 5 : ℝ) ≤ Real.log (5 / 4) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 5)
  rw [show (4 / 5 : ℝ) = (5 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
  linarith

private lemma four_fifths_mul_le_log_one_add {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 4) :
    (4 / 5 : ℝ) * r ≤ Real.log (1 + r) := by
  have h1 : 0 < (1 + r)⁻¹ := by positivity
  have h := Real.log_le_sub_one_of_pos h1
  rw [Real.log_inv] at h
  have hsub : 1 - (1 + r)⁻¹ = r / (1 + r) := by
    have hne : 1 + r ≠ 0 := by linarith
    field_simp [hne]; ring
  have hdiv : (4 / 5 : ℝ) * r ≤ r / (1 + r) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  linarith

end Helpers

section ComplexityCore

/-- Unified three-regime strongly convex suboptimality envelope across warm-up
(`S ≤ epochThreshold n`), large-`n` (`ς ≤ n`), and small-`n` (`n < ς`) epochs. -/
def scObjBound (c1 c_out : ℝ) (n : ℕ) (ς D0 ΓT : ℝ) (S : ℕ) : ℝ :=
  if S ≤ epochThreshold n then c1 * D0 * (Real.log S + 2) / (2 : ℝ) ^ (S + 1)
  else @ite _ (ς ≤ (n : ℝ)) (Classical.propDecidable _)
    ((4 / 5 : ℝ) ^ (S - epochThreshold n) * (c_out * D0 * (Real.log S + 2) / (n : ℝ)))
    ((1 / ΓT) ^ (S - epochThreshold n) * (c_out * D0 * (Real.log S + 2) / (n : ℝ)))

lemma scObjBound_def (c1 c_out : ℝ) (n : ℕ) (ς D0 ΓT : ℝ) (S : ℕ) :
    scObjBound c1 c_out n ς D0 ΓT S =
      if S ≤ epochThreshold n then c1 * D0 * (Real.log S + 2) / (2 : ℝ) ^ (S + 1)
      else @ite _ (ς ≤ (n : ℝ)) (Classical.propDecidable _)
        ((4 / 5 : ℝ) ^ (S - epochThreshold n) * (c_out * D0 * (Real.log S + 2) / (n : ℝ)))
        ((1 / ΓT) ^ (S - epochThreshold n) * (c_out * D0 * (Real.log S + 2) / (n : ℝ))) := by
  rfl

private lemma sc_small_epoch_S_bound {c D0 δ : ℝ} (hc : 1 ≤ c) (hD0 : 0 < D0) (hδ : 0 < δ)
    {S : ℕ} (hS2 : 2 ≤ S) (h2δ : 2 * δ ≤ c * D0)
    (hfail : δ < c * D0 * (Real.log ((S - 1 : ℕ) : ℝ) + 2) / (2 : ℝ) ^ S) :
    let R := Real.log (max 1 (2 * c * D0 / δ))
    (S : ℝ) ≤ 3 * R ∧ (2 : ℝ) ^ S ≤ c * D0 * (R + 2) / δ := by
  dsimp only; set R := Real.log (max 1 (2 * c * D0 / δ))
  have hS1 : 1 ≤ S := by omega
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.2 hS1
  have hSm1_pos : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < S - 1)
  have hsub : ((S - 1 : ℕ) : ℝ) = (S : ℝ) - 1 := by rw [Nat.cast_sub hS1, Nat.cast_one]
  have hlog_le : Real.log ((S - 1 : ℕ) : ℝ) + 2 ≤ (S : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hSm1_pos]
  have hfail_mul : δ * (2 : ℝ) ^ S < c * D0 * (Real.log ((S - 1 : ℕ) : ℝ) + 2) := by
    have := (lt_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ S)).1 hfail; linarith
  have h2S : (2 : ℝ) ^ S < c * D0 * (S : ℝ) / δ := by
    rw [lt_div_iff₀ hδ]
    have := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ c * D0); linarith
  have hsq : (S : ℝ) ^ 2 ≤ 2 * (2 : ℝ) ^ S := by exact_mod_cast sq_le_two_mul_two_pow S
  have hS_crude : (S : ℝ) ≤ 2 * c * D0 / δ := by
    have hmul : (S : ℝ) * (S : ℝ) ≤ (2 * c * D0 / δ) * (S : ℝ) := by
      linarith [hsq, h2S, show (S : ℝ) ^ 2 = (S : ℝ) * (S : ℝ) by ring,
        show 2 * (c * D0 * (S : ℝ) / δ) = (2 * c * D0 / δ) * (S : ℝ) by ring]
    exact le_of_mul_le_mul_right hmul hS_pos
  have hmax : max 1 (2 * c * D0 / δ) = 2 * c * D0 / δ :=
    max_eq_right (by rw [le_div_iff₀ hδ]; linarith)
  have h2S_log : (S : ℝ) * Real.log 2 ≤ 2 * R := by
    have hl := Real.log_le_log (by positivity)
      (h2S.le.trans_eq (by ring : c * D0 * (S : ℝ) / δ = c * D0 / δ * (S : ℝ)))
    rw [Real.log_pow, Real.log_mul (by positivity) hS_pos.ne'] at hl
    have hc_pos : 0 < c := by linarith
    have hl1 : Real.log (c * D0 / δ) ≤ R := by
      dsimp only [R]; rw [hmax]
      exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by nlinarith) hδ.le)
    have hl2 : Real.log (S : ℝ) ≤ R := by
      dsimp only [R]; rw [hmax]; exact Real.log_le_log hS_pos hS_crude
    linarith
  have hR_nn : 0 ≤ R := Real.log_nonneg (le_max_left _ _)
  have hS_3R : (S : ℝ) ≤ 3 * R := by nlinarith [two_lt_three_mul_log_two]
  have hlog_R : Real.log ((S - 1 : ℕ) : ℝ) ≤ R := by
    dsimp only [R]; rw [hmax]
    exact Real.log_le_log hSm1_pos (le_trans (by exact_mod_cast Nat.sub_le S 1) hS_crude)
  have h2S_bd : (2 : ℝ) ^ S ≤ c * D0 * (R + 2) / δ := by
    rw [le_div_iff₀ hδ]
    have := mul_le_mul_of_nonneg_left (by linarith : Real.log ((S - 1 : ℕ) : ℝ) + 2 ≤ R + 2)
      (by positivity : 0 ≤ c * D0)
    linarith
  exact ⟨hS_3R, h2S_bd⟩

private lemma sc_post_threshold_n_bound {c1 D0 δ : ℝ} {n : ℕ} (hc1 : 0 ≤ c1) (hD0 : 0 ≤ D0)
    (hδ : 0 < δ) (hn : 0 < n)
    (hth : δ < c1 * D0 * (Real.log (epochThreshold n : ℝ) + 2) / (2 : ℝ) ^ (epochThreshold n + 1)) :
    let Rlg := Real.log (max 2 (3 * c1 * D0 / (2 * δ)))
    (epochThreshold n : ℝ) ≤ 3 * Rlg + 1 ∧
      (n : ℝ) ≤ (c1 * (3 * Rlg + 2) / 2) * (D0 / δ) := by
  dsimp only; set s0 := epochThreshold n; set Rlg := Real.log (max 2 (3 * c1 * D0 / (2 * δ)))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs0_1 : 1 ≤ s0 := epochThreshold_pos n
  have hs0_log : (s0 : ℝ) ≤ Real.log n / Real.log 2 + 1 := epochThreshold_le_log hn
  have hlog_n_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hlog2_inv : Real.log n / Real.log 2 ≤ 3 / 2 * Real.log n := by
    have hpos := Real.log_pos one_lt_two
    have hm := mul_le_mul_of_nonneg_left two_lt_three_mul_log_two.le hlog_n_nn
    rw [div_le_iff₀ hpos]; linarith
  have hsqrt_n : Real.log n ≤ 2 * (Real.sqrt n - 1) := by
    have hsq : Real.log n = Real.log (Real.sqrt n ^ 2) := by rw [Real.sq_sqrt hn_pos.le]
    rw [hsq, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hn_pos)]
  have hs0_sqrt : Real.log (s0 : ℝ) + 2 ≤ 3 * Real.sqrt n := by
    have hlog_s0 : Real.log (s0 : ℝ) ≤ (s0 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by exact_mod_cast hs0_1)
    linarith
  have h2n_pow : 2 * (n : ℝ) ≤ (2 : ℝ) ^ (s0 + 1) := by
    have := nat_le_two_pow_epochThreshold n; rw [pow_succ]; linarith
  have h2n_lt : 2 * (n : ℝ) * δ < c1 * D0 * (Real.log (s0 : ℝ) + 2) := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ (s0 + 1))).1 hth
    have h2 : 2 * (n : ℝ) * δ ≤ (2 : ℝ) ^ (s0 + 1) * δ := mul_le_mul_of_nonneg_right h2n_pow hδ.le
    linarith
  have hsqrt_lt : Real.sqrt n < 3 * c1 * D0 / (2 * δ) := by
    have h1 : 2 * (Real.sqrt n ^ 2) * δ < c1 * D0 * (3 * Real.sqrt n) := by
      rw [Real.sq_sqrt hn_pos.le]
      have hmul := mul_le_mul_of_nonneg_left hs0_sqrt (mul_nonneg hc1 hD0)
      linarith
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [show 2 * (Real.sqrt n ^ 2) * δ = (2 * δ * Real.sqrt n) * Real.sqrt n by ring,
      show c1 * D0 * (3 * Real.sqrt n) = (3 * c1 * D0) * Real.sqrt n by ring]
  have hn_sq_lt : (n : ℝ) < (3 * c1 * D0 / (2 * δ)) ^ 2 := by
    rw [← Real.sq_sqrt hn_pos.le]
    exact pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) (by norm_num)
  have hlog_R : Real.log n ≤ 2 * Rlg := by
    have hlt := Real.log_lt_log hn_pos hn_sq_lt
    rw [Real.log_pow, Nat.cast_ofNat] at hlt
    have hl : Real.log (3 * c1 * D0 / (2 * δ)) ≤ Rlg := by
      rcases eq_or_lt_of_le (mul_nonneg hc1 hD0) with h0 | hpos
      · have hz : 3 * c1 * D0 / (2 * δ) = 0 := by rw [mul_assoc, ← h0, mul_zero, zero_div]
        rw [hz, Real.log_zero]; dsimp only [Rlg]
        exact Real.log_nonneg (by linarith [le_max_left (2 : ℝ) (3 * c1 * D0 / (2 * δ))])
      · have h3pos : 0 < 3 * c1 * D0 := by nlinarith
        exact Real.log_le_log (div_pos h3pos (by positivity)) (le_max_right _ _)
    linarith
  have hs0_Rlg : (s0 : ℝ) ≤ 3 * Rlg + 1 := by linarith
  have hn_bd : (n : ℝ) ≤ (c1 * (3 * Rlg + 2) / 2) * (D0 / δ) := by
    have hlog_s0 : Real.log (s0 : ℝ) ≤ (s0 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by exact_mod_cast hs0_1)
    have h1 : (n : ℝ) ≤ c1 * D0 * (Real.log (s0 : ℝ) + 2) / (2 * δ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : c1 * D0 * (Real.log (s0 : ℝ) + 2) / (2 * δ) ≤
        c1 * D0 * (3 * Rlg + 2) / (2 * δ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc1 hD0)) (by positivity)
    exact (h1.trans h2).trans_eq (by ring)
  exact ⟨hs0_Rlg, hn_bd⟩

private lemma sc_log_quad_S_bound {M R0 : ℝ} (hM : 0 ≤ M)
    {s0 k : ℕ} (hs0 : 1 ≤ s0) (hk1 : 1 ≤ k) (hs0_R : (s0 : ℝ) ≤ R0)
    (hquad_raw : (k : ℝ) ^ 2 ≤ M * (Real.log ((s0 + (k + 1) : ℕ) : ℝ) + 2)) :
    (k : ℝ) ≤ 1 + M * (Real.log (R0 + 1) + 3.5) ∧
      Real.log ((s0 + (k + 1) : ℕ) : ℝ) + 2 ≤
        Real.log (R0 + 2 + M * (Real.log (R0 + 1) + 3.5)) + 2 := by
  have h1s0 : (1 : ℝ) ≤ s0 := by exact_mod_cast hs0
  have hR0_1 : (1 : ℝ) ≤ R0 := h1s0.trans hs0_R
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have hSk_pos : (0 : ℝ) < ((s0 + (k + 1) : ℕ) : ℝ) := by positivity
  have hprod : ((s0 + (k + 1) : ℕ) : ℝ) ≤ 2 * ((s0 : ℝ) + 1) * (k : ℝ) := by
    have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    push_cast; nlinarith
  have hlog_prod : Real.log ((s0 + (k + 1) : ℕ) : ℝ) + 2 ≤
      Real.log (R0 + 1) + 3 + (k : ℝ) / 2 := by
    have h1 := Real.log_le_log hSk_pos hprod
    rw [Real.log_mul (by positivity) hk_pos.ne', Real.log_mul (by norm_num) (by positivity)] at h1
    have hlog_s0 : Real.log ((s0 : ℝ) + 1) ≤ Real.log (R0 + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith [log_two_lt_one, log_le_half_self hk_pos]
  have hk_quad : (k : ℝ) ^ 2 ≤ M * (Real.log (R0 + 1) + 3) + (M / 2) * (k : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hlog_prod hM
    linarith
  have hk_bd : (k : ℝ) ≤ 1 + M * (Real.log (R0 + 1) + 3.5) := by
    by_contra hlt; push Not at hlt
    have hlog_nn : 0 ≤ Real.log (R0 + 1) := Real.log_nonneg (by linarith)
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hMlt : M * (Real.log (R0 + 1) + 3.5) < (k : ℝ) := by linarith
    have hsq_lt : M * (Real.log (R0 + 1) + 3) + (M / 2) * (k : ℝ) < (k : ℝ) * (k : ℝ) := by
      calc M * (Real.log (R0 + 1) + 3) + (M / 2) * (k : ℝ)
          ≤ M * (Real.log (R0 + 1) + 3) * (k : ℝ) + (M / 2) * (k : ℝ) := by
              nlinarith [mul_nonneg hM (by positivity : 0 ≤ Real.log (R0 + 1) + 3)]
        _ = M * (Real.log (R0 + 1) + 3.5) * (k : ℝ) := by ring
        _ < (k : ℝ) * (k : ℝ) := mul_lt_mul_of_pos_right hMlt hk_pos
    linarith [show (k : ℝ) * (k : ℝ) = (k : ℝ) ^ 2 by ring]
  have hS_bd : ((s0 + (k + 1) : ℕ) : ℝ) ≤ R0 + 2 + M * (Real.log (R0 + 1) + 3.5) := by
    push_cast; linarith
  exact ⟨hk_bd, by linarith [Real.log_le_log hSk_pos hS_bd]⟩

private lemma scObjBound_anti_le {c : ℝ} (hc : 0 ≤ c) {D0 : ℝ} (hD0 : 0 ≤ D0)
    {s1 s2 : ℕ} (h1 : 1 ≤ s1) (hle : s1 ≤ s2) :
    c * D0 * (Real.log s2 + 2) / (2 : ℝ) ^ (s2 + 1) ≤
      c * D0 * (Real.log s1 + 2) / (2 : ℝ) ^ (s1 + 1) := by
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hm1 : 1 ≤ m := h1.trans hm; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm1
    have hlog_sub : Real.log ((m + 1 : ℕ) : ℝ) - Real.log m ≤ 1 := by
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
      have hinv : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm1)
      have hdiv : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = (m : ℝ)⁻¹ := by
        push_cast; field_simp [hm_pos.ne']; ring
      linarith [Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)]
    have hlog_nn : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm1)
    have hlog2 : Real.log ((m + 1 : ℕ) : ℝ) + 2 ≤ 2 * (Real.log m + 2) := by linarith
    have hnum : c * D0 * (Real.log ((m + 1 : ℕ) : ℝ) + 2) ≤ 2 * (c * D0 * (Real.log m + 2)) :=
      (mul_le_mul_of_nonneg_left hlog2 (mul_nonneg hc hD0)).trans_eq (by ring)
    have hstep : c * D0 * (Real.log ((m + 1 : ℕ) : ℝ) + 2) / (2 : ℝ) ^ (m + 1 + 1) ≤
        c * D0 * (Real.log m + 2) / (2 : ℝ) ^ (m + 1) := by
      rw [pow_succ ((2 : ℝ)) (m + 1)]
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)
    exact hstep.trans ih

private lemma sc_post_fail_pow_le {c1 c_out D0 δ q : ℝ} {n S : ℕ} (hc1 : 0 ≤ c1)
    (hcout : c1 ≤ c_out) (hD0_pos : 0 < D0) (hδ : 0 < δ) (hn : 0 < n)
    (hs0_lt_S : epochThreshold n < S) (hq_pos : 0 < q)
    (hfail_s0 : δ < c1 * D0 * (Real.log (epochThreshold n : ℝ) + 2) /
      (2 : ℝ) ^ (epochThreshold n + 1))
    (hfail_prev : epochThreshold n < S - 1 →
      δ < (1 / q) ^ (S - epochThreshold n - 1) *
        (c_out * D0 * (Real.log ((S - 1 : ℕ) : ℝ) + 2) / (n : ℝ))) :
    q ^ (S - epochThreshold n - 1) ≤ c_out * D0 * (Real.log (S : ℝ) + 2) / ((n : ℝ) * δ) := by
  set s0 := epochThreshold n
  have hcout_nn : 0 ≤ c_out := hc1.trans hcout
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs0_1 : 1 ≤ s0 := epochThreshold_pos n
  by_cases hm_eq : S - s0 = 1
  · have hk0 : S - s0 - 1 = 0 := by omega
    have h2n_pow : 2 * (n : ℝ) ≤ (2 : ℝ) ^ (s0 + 1) := by
      have := nat_le_two_pow_epochThreshold n; rw [pow_succ]; linarith
    have hlog_le : Real.log (s0 : ℝ) + 2 ≤ Real.log (S : ℝ) + 2 := by
      linarith [Real.log_le_log (Nat.cast_pos.2 hs0_1) (Nat.cast_le.2 hs0_lt_S.le)]
    have h1 := (lt_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ (s0 + 1))).1 hfail_s0
    have h2 : 2 * (n : ℝ) * δ ≤ (2 : ℝ) ^ (s0 + 1) * δ :=
      mul_le_mul_of_nonneg_right h2n_pow hδ.le
    have hlog_nn : 0 ≤ Real.log (s0 : ℝ) + 2 := by
      linarith [Real.log_nonneg (by exact_mod_cast hs0_1 : (1 : ℝ) ≤ s0)]
    have hc_le : c1 * D0 * (Real.log (s0 : ℝ) + 2) ≤
        2 * (c_out * D0 * (Real.log (S : ℝ) + 2)) := by
      have hcd := mul_le_mul_of_nonneg_right hcout hD0_pos.le
      have hm := mul_le_mul hcd hlog_le hlog_nn (mul_nonneg hcout_nn hD0_pos.le)
      have hnn : 0 ≤ c_out * D0 * (Real.log (S : ℝ) + 2) :=
        mul_nonneg (mul_nonneg hcout_nn hD0_pos.le) (hlog_nn.trans hlog_le)
      linarith only [hm, hnn]
    rw [hk0, pow_zero, le_div_iff₀ (by positivity)]; linarith only [h1, h2, hc_le]
  · have hs0_lt_prev : s0 < S - 1 := by omega
    have hfail := hfail_prev hs0_lt_prev
    have hlog_le : Real.log ((S - 1 : ℕ) : ℝ) + 2 ≤ Real.log (S : ℝ) + 2 := by
      linarith [Real.log_le_log (Nat.cast_pos.2 (by omega)) (Nat.cast_le.2 (Nat.sub_le S 1))]
    rw [one_div, inv_pow, inv_mul_eq_div, lt_div_iff₀ (pow_pos hq_pos _)] at hfail
    have hle : δ * q ^ (S - s0 - 1) ≤ c_out * D0 * (Real.log (S : ℝ) + 2) / (n : ℝ) :=
      hfail.le.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog_le (mul_nonneg hcout_nn hD0_pos.le)) hn_pos.le)
    exact (le_div_iff₀ (by positivity)).2 (((le_div_iff₀ hn_pos).1 hle).trans_eq' (by ring))

private lemma sc_coro5_warmup {c1 : ℝ} (hc1 : 1 ≤ c1) {n S : ℕ} (hn : 0 < n) {L τ D D0 δ : ℝ}
    (hL : 0 < L) (hτ : 0 < τ) (hD0 : 0 < D0) (hδ : 0 < δ) (sched : ArcsSchedule)
    (hT : sched.T = scArcsT n) (hγτ : ∀ s, 0 ≤ sched.γ s ∧ sched.γ s * τ ≤ 1)
    (hη_le : ∀ s ≤ epochThreshold n, ∀ t, sched.η s t = D0 / ((s : ℝ) * (scArcsT n s : ℝ) * L))
    (hS1 : 1 ≤ S) (hS_le : S ≤ epochThreshold n)
    (hmin1 : 1 < S → δ < c1 * D0 * (Real.log (1 : ℕ) + 2) / (2 : ℝ) ^ (1 + 1))
    (hmin_prev : 2 ≤ S →
      δ < c1 * D0 * (Real.log ((S - 1 : ℕ) : ℝ) + 2) / (2 : ℝ) ^ (S - 1 + 1)) :
    let R := Real.log (max 1 (2 * c1 * D0 / δ))
    (arcsGQOCalls (scArcsT n) n S : ℝ) ≤ (3 * R + 5) * (n : ℝ) ∧
      (arcsLOCalls sched τ D S : ℝ) ≤ 16 * (L * D ^ 2 / D0) + 8 +
        (12 * c1 ^ 2 * L * D ^ 2 * D0 * R * (R + 2) ^ 2 + 2 * c1 ^ 2 * D0 ^ 2 * (R + 2)) /
          δ ^ 2 := by
  dsimp only; set R := Real.log (max 1 (2 * c1 * D0 / δ))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hR_nn : 0 ≤ R := Real.log_nonneg (le_max_left _ _)
  by_cases hS_eq : S = 1
  · have hGQO : (arcsGQOCalls (scArcsT n) n S : ℝ) ≤ (3 * R + 5) * (n : ℝ) := by
      have hg : (arcsGQOCalls (scArcsT n) n S : ℝ) ≤ ((S : ℝ) + 4) * (n : ℝ) := by
        exact_mod_cast sc_arcsGQOCalls_le_of_le hn hS_le
      rw [hS_eq] at hg ⊢; norm_num at hg; nlinarith [hR_nn, hn_pos]
    have hLO : (arcsLOCalls sched τ D S : ℝ) ≤ 16 * (L * D ^ 2 / D0) + 8 +
        (12 * c1 ^ 2 * L * D ^ 2 * D0 * R * (R + 2) ^ 2 +
          2 * c1 ^ 2 * D0 ^ 2 * (R + 2)) / δ ^ 2 := by
      have hrem : 0 ≤ (12 * c1 ^ 2 * L * D ^ 2 * D0 * R * (R + 2) ^ 2 +
          2 * c1 ^ 2 * D0 ^ 2 * (R + 2)) / δ ^ 2 := by positivity
      have hl := sc_arcsLOCalls_le_of_le (D := D) hL hτ.le hD0 sched hT hγτ hη_le hS_le
      rw [hS_eq] at hl ⊢; norm_num at hl
      linarith only [hl, hrem,
        show 4 * (L * D ^ 2 / D0) * 4 + 8 = 16 * (L * D ^ 2 / D0) + 8 by ring]
    exact ⟨hGQO, hLO⟩
  · have hS2 : 2 ≤ S := by omega
    have h1 := hmin1 hS2; norm_num at h1
    have hfail := hmin_prev hS2
    rw [Nat.sub_add_cancel hS1] at hfail
    obtain ⟨hS_3R, h2S_bd⟩ := sc_small_epoch_S_bound hc1 hD0 hδ hS2 (by linarith) hfail
    have hg : (arcsGQOCalls (scArcsT n) n S : ℝ) ≤ ((S : ℝ) + 4) * (n : ℝ) := by
      exact_mod_cast sc_arcsGQOCalls_le_of_le hn hS_le
    have hGQO : (arcsGQOCalls (scArcsT n) n S : ℝ) ≤ (3 * R + 5) * (n : ℝ) := by
      nlinarith [hn_pos]
    have hl := sc_arcsLOCalls_le_of_le (D := D) hL hτ.le hD0 sched hT hγτ hη_le hS_le
    have h4S : (4 : ℝ) ^ S ≤ (c1 * D0 * (R + 2) / δ) ^ 2 := by
      rw [show (4 : ℝ) ^ S = ((2 : ℝ) ^ S) ^ 2 by rw [← pow_mul, mul_comm S 2, pow_mul]; norm_num]
      exact pow_le_pow_left₀ (by positivity) h2S_bd 2
    have ht1 : 4 * (L * D ^ 2 / D0) * (S : ℝ) * (4 : ℝ) ^ S ≤
        12 * c1 ^ 2 * L * D ^ 2 * D0 * R * (R + 2) ^ 2 / δ ^ 2 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hS_3R (by positivity)) h4S
        (by positivity) (by positivity)).trans_eq (by
          dsimp only [R]; field_simp [hD0.ne', hδ.ne']; ring)
    have h4_le : (4 : ℝ) ≤ 2 * c1 * D0 / δ := by rw [le_div_iff₀ hδ]; linarith
    have ht2 : 4 * (2 : ℝ) ^ S ≤ 2 * c1 ^ 2 * D0 ^ 2 * (R + 2) / δ ^ 2 := by
      have hstep1 := mul_le_mul_of_nonneg_left h2S_bd (by norm_num : (0 : ℝ) ≤ 4)
      have hstep2 := mul_le_mul_of_nonneg_right h4_le (by positivity : 0 ≤ c1 * D0 * (R + 2) / δ)
      have heq : (2 * c1 * D0 / δ) * (c1 * D0 * (R + 2) / δ) =
          2 * c1 ^ 2 * D0 ^ 2 * (R + 2) / δ ^ 2 := by ring
      dsimp only [R] at hstep1 hstep2 heq ⊢; linarith
    have h16nn : 0 ≤ 16 * (L * D ^ 2 / D0) + 8 := by positivity
    have hhl_split : 4 * (L * D ^ 2 / D0) * (S : ℝ) * (4 : ℝ) ^ S + 4 * (2 : ℝ) ^ S ≤
        (12 * c1 ^ 2 * L * D ^ 2 * D0 * R * (R + 2) ^ 2 +
          2 * c1 ^ 2 * D0 ^ 2 * (R + 2)) / δ ^ 2 := by
      rw [add_div]; exact add_le_add ht1 ht2
    exact ⟨hGQO, by linarith⟩

private lemma sc_coro5_large {c1 c_out : ℝ} (hc1 : 1 ≤ c1) (hcout_pos : 0 < c_out) {n S : ℕ}
    (hn : 0 < n) (hs0_lt_S : epochThreshold n < S) {L τ D D0 δ Rlg Λlg Mlg : ℝ} (hL : 0 < L)
    (hτ : 0 < τ) (hD0_pos : 0 < D0) (hδ : 0 < δ) (hRlg_nn : 0 ≤ Rlg) (hΛlg_nn : 0 ≤ Λlg)
    (hMlg_nn : 0 ≤ Mlg) (hs0_Rlg : (epochThreshold n : ℝ) ≤ 3 * Rlg + 1)
    (hn_bd : (n : ℝ) ≤ (c1 * (3 * Rlg + 2) / 2) * (D0 / δ))
    (hpow_Λ : (5 / 4 : ℝ) ^ (S - epochThreshold n - 1) ≤ c_out * D0 * Λlg / ((n : ℝ) * δ))
    (hk_Mlg : ((S - epochThreshold n - 1 : ℕ) : ℝ) ≤ 5 * Mlg)
    (hS_Mlg : (S : ℝ) ≤ 3 * Rlg + 2 + 5 * Mlg) (sched : ArcsSchedule) (hT : sched.T = scArcsT n)
    (hγτ : ∀ s, 0 ≤ sched.γ s ∧ sched.γ s * τ ≤ 1)
    (hη_le : ∀ s ≤ epochThreshold n, ∀ t, sched.η s t = D0 / ((s : ℝ) * (scArcsT n s : ℝ) * L))
    (hη_ge : ∀ s, epochThreshold n < s → ∀ t,
      sched.η s t = (4 / 5 : ℝ) ^ (s - epochThreshold n - 1) * D0 / ((s : ℝ) * (n : ℝ) * L)) :
    (arcsGQOCalls (scArcsT n) n S : ℝ) ≤ (3 * Rlg + 8 + 15 * Mlg) * (n : ℝ) ∧
      (arcsLOCalls sched τ D S : ℝ) ≤
        ((16 * L * D ^ 2 * (3 * Rlg + 1) ^ 2 + 60 * c_out * L * D ^ 2 *
            (3 * Rlg + 2 + 5 * Mlg) * Λlg) * (c1 * (3 * Rlg + 2) / 2) ^ 2 * D0 +
          (20 * Mlg + 12) * (c1 * (3 * Rlg + 2) / 2) ^ 2 * D0 ^ 2) / δ ^ 2 := by
  set s0 := epochThreshold n; set m : ℕ := S - s0; set k : ℕ := m - 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hm_Mlg : (m : ℝ) ≤ 1 + 5 * Mlg := by
    have : (m : ℝ) = (k : ℝ) + 1 := by rw [show m = k + 1 by omega, Nat.cast_add, Nat.cast_one]
    linarith
  have hGQO : (arcsGQOCalls (scArcsT n) n S : ℝ) ≤ (3 * Rlg + 8 + 15 * Mlg) * (n : ℝ) := by
    have hg : (arcsGQOCalls (scArcsT n) n S : ℝ) ≤
        ((s0 : ℝ) + 4) * (n : ℝ) + 3 * (m : ℝ) * (n : ℝ) := by
      exact_mod_cast sc_arcsGQOCalls_le_of_gt hn hs0_lt_S
    nlinarith [hn_pos]
  have hLO_raw : (arcsLOCalls sched τ D S : ℝ) ≤
      (16 * (L * D ^ 2 / D0) * (s0 : ℝ) ^ 2 + 8) * (n : ℝ) ^ 2 +
        60 * (L * D ^ 2 / D0) * (S : ℝ) * (n : ℝ) ^ 2 * (5 / 4 : ℝ) ^ k +
        4 * (m : ℝ) * (n : ℝ) :=
    sc_arcsLOCalls_le_of_gt_large (D := D) hn hL hτ.le hD0_pos sched hT hγτ hη_le hη_ge
      hs0_lt_S
  set B := c1 * (3 * Rlg + 2) / 2
  have hB_ge : 1 ≤ B := by
    have h3 : (1 : ℝ) ≤ 3 * Rlg + 2 := by linarith
    dsimp only [B]; nlinarith
  have hB_le_sq : B ≤ B ^ 2 := by nlinarith
  have hn2_le : (n : ℝ) ^ 2 ≤ B ^ 2 * D0 ^ 2 / δ ^ 2 :=
    (pow_le_pow_left₀ hn_pos.le hn_bd 2).trans_eq (by ring)
  have hn_div_δ : (n : ℝ) / δ ≤ B * D0 / δ ^ 2 :=
    (div_le_div_of_nonneg_right hn_bd hδ.le).trans_eq (by ring)
  have hs0_sq : (s0 : ℝ) ^ 2 ≤ (3 * Rlg + 1) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs0_Rlg 2
  have hn1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  have hmn : 4 * (m : ℝ) * (n : ℝ) ≤ (20 * Mlg + 4) * (n : ℝ) ^ 2 := by
    have : 4 * (m : ℝ) ≤ 20 * Mlg + 4 := by linarith
    nlinarith [sq_nonneg (n : ℝ)]
  have h1 : 16 * (L * D ^ 2 / D0) * (s0 : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤
      16 * L * D ^ 2 * (3 * Rlg + 1) ^ 2 * B ^ 2 * D0 / δ ^ 2 := by
    have hm := mul_le_mul hs0_sq hn2_le (by positivity) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 16 * (L * D ^ 2 / D0))
    refine (le_of_eq (by ring)).trans (hm2.trans_eq ?_)
    field_simp [hD0_pos.ne', hδ.ne']
  have h2 : (20 * Mlg + 12) * (n : ℝ) ^ 2 ≤ (20 * Mlg + 12) * B ^ 2 * D0 ^ 2 / δ ^ 2 :=
    (mul_le_mul_of_nonneg_left hn2_le (by positivity : 0 ≤ 20 * Mlg + 12)).trans_eq (by ring)
  have hp1 : (16 * (L * D ^ 2 / D0) * (s0 : ℝ) ^ 2 + 8) * (n : ℝ) ^ 2 + 4 * (m : ℝ) * (n : ℝ) ≤
      (16 * L * D ^ 2 * (3 * Rlg + 1) ^ 2 * B ^ 2 * D0 + (20 * Mlg + 12) * B ^ 2 * D0 ^ 2) /
        δ ^ 2 := by rw [add_div]; linarith only [hmn, h1, h2]
  have h54 : (n : ℝ) ^ 2 * (5 / 4 : ℝ) ^ k ≤ c_out * D0 * Λlg * ((n : ℝ) / δ) :=
    (mul_le_mul_of_nonneg_left hpow_Λ (sq_nonneg (n : ℝ))).trans_eq (by
      field_simp [hn_pos.ne', hδ.ne'])
  have h54' : (n : ℝ) ^ 2 * (5 / 4 : ℝ) ^ k ≤ c_out * D0 * Λlg * (B * D0 / δ ^ 2) :=
    h54.trans (mul_le_mul_of_nonneg_left hn_div_δ (by positivity))
  have hS54 := mul_le_mul hS_Mlg h54' (by positivity) (by positivity)
  have hp2 : 60 * (L * D ^ 2 / D0) * (S : ℝ) * (n : ℝ) ^ 2 * (5 / 4 : ℝ) ^ k ≤
      60 * c_out * L * D ^ 2 * (3 * Rlg + 2 + 5 * Mlg) * Λlg * B * D0 / δ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hS54 (by positivity : 0 ≤ 60 * (L * D ^ 2 / D0))
    refine (le_of_eq (by ring)).trans (hm.trans_eq ?_); field_simp [hD0_pos.ne', hδ.ne']
  have hp2' : 60 * c_out * L * D ^ 2 * (3 * Rlg + 2 + 5 * Mlg) * Λlg * B * D0 / δ ^ 2 ≤
      60 * c_out * L * D ^ 2 * (3 * Rlg + 2 + 5 * Mlg) * Λlg * B ^ 2 * D0 / δ ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_le_sq
      (by positivity : 0 ≤ 60 * c_out * L * D ^ 2 * (3 * Rlg + 2 + 5 * Mlg) * Λlg))
      hD0_pos.le).trans_eq (by ring)
  have hp2'' := hp2.trans hp2'
  have hLO : (arcsLOCalls sched τ D S : ℝ) ≤
      ((16 * L * D ^ 2 * (3 * Rlg + 1) ^ 2 + 60 * c_out * L * D ^ 2 *
          (3 * Rlg + 2 + 5 * Mlg) * Λlg) * B ^ 2 * D0 +
        (20 * Mlg + 12) * B ^ 2 * D0 ^ 2) / δ ^ 2 := by
    have hsplit : (16 * (L * D ^ 2 / D0) * (s0 : ℝ) ^ 2 + 8) * (n : ℝ) ^ 2 =
        16 * (L * D ^ 2 / D0) * (s0 : ℝ) ^ 2 * (n : ℝ) ^ 2 + 8 * (n : ℝ) ^ 2 := by ring
    have hsum : (arcsLOCalls sched τ D S : ℝ) ≤
        (16 * L * D ^ 2 * (3 * Rlg + 1) ^ 2 * B ^ 2 * D0 +
          (20 * Mlg + 12) * B ^ 2 * D0 ^ 2) / δ ^ 2 +
        60 * c_out * L * D ^ 2 * (3 * Rlg + 2 + 5 * Mlg) * Λlg * B ^ 2 * D0 / δ ^ 2 := by
      linarith only [hLO_raw, hp1, hp2'']
    exact hsum.trans_eq (by ring)
  exact ⟨hGQO, hLO⟩

private lemma sc_coro5_small {c_out : ℝ} (hcout_pos : 0 < c_out) {n S : ℕ} (hn : 0 < n)
    (hs0_lt_S : epochThreshold n < S) {L τ D D0 δ r ΓT Kτ log2n Λsc Msc : ℝ} (hL : 0 < L)
    (hτ : 0 < τ) (hD0_pos : 0 < D0) (hδ : 0 < δ) (hr0 : 0 < r) (hr_inv : 1 / r ≤ Kτ)
    (hΓ_lb : 1 + r ≤ ΓT) (hΓ2 : ΓT ≤ 2) (hKτ : 0 < Kτ) (hlog2n_nn : 0 ≤ log2n)
    (hΛ_ge2 : 2 ≤ Λsc) (hMsc_nn : 0 ≤ Msc) (hs0_log : (epochThreshold n : ℝ) ≤ log2n + 1)
    (hΓk_le : ΓT ^ (S - epochThreshold n - 1) ≤ c_out * D0 * Λsc / ((n : ℝ) * δ))
    (hk_Msc : ((S - epochThreshold n - 1 : ℕ) : ℝ) ≤ (5 / (4 * r)) * Msc)
    (hk_Kτ : ((S - epochThreshold n - 1 : ℕ) : ℝ) ≤ 5 / 4 * Kτ * Msc)
    (hS_bd : (S : ℝ) ≤ log2n + 2 + 5 / 4 * Kτ * Msc)
    (hfail2 : 1 ≤ c_out * D0 * Λsc / (2 * (n : ℝ) * δ)) (sched : ArcsSchedule)
    (hT : sched.T = scArcsT n) (hγτ : ∀ s, 0 ≤ sched.γ s ∧ sched.γ s * τ ≤ 1)
    (hη_le : ∀ s ≤ epochThreshold n, ∀ t, sched.η s t = D0 / ((s : ℝ) * (scArcsT n s : ℝ) * L))
    (hη_lt : ∀ s, epochThreshold n < s → ∀ t,
      sched.η s t = (1 / ΓT) ^ (s - epochThreshold n - 1) * D0 / ((s : ℝ) * (n : ℝ) * L)) :
    (arcsGQOCalls (scArcsT n) n S : ℝ) ≤
        (log2n + 8) * (n : ℝ) + (15 / 4 : ℝ) * ((n : ℝ) / r) * Msc ∧
      (arcsLOCalls sched τ D S : ℝ) ≤
        (16 * (L * D ^ 2 / D0) * (log2n + 1) ^ 2 + 12) * (n : ℝ) ^ 2 +
        (24 * c_out * L * D ^ 2 * (log2n + 2 + 5 / 4 * Kτ * Msc) +
          5 / 2 * c_out * D0 * Msc) * Kτ * Λsc * ((n : ℝ) / δ) := by
  set s0 := epochThreshold n; set m : ℕ := S - s0; set k : ℕ := m - 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hΛsc_nn : 0 ≤ Λsc := by linarith
  have hΓ1 : 1 < ΓT := by linarith
  have hm_Msc : (m : ℝ) ≤ 1 + (5 / (4 * r)) * Msc := by
    have : (m : ℝ) = (k : ℝ) + 1 := by rw [show m = k + 1 by omega, Nat.cast_add, Nat.cast_one]
    linarith
  have hGQO : (arcsGQOCalls (scArcsT n) n S : ℝ) ≤
      (log2n + 8) * (n : ℝ) + (15 / 4 : ℝ) * ((n : ℝ) / r) * Msc := by
    have hg : (arcsGQOCalls (scArcsT n) n S : ℝ) ≤
        ((s0 : ℝ) + 4) * (n : ℝ) + 3 * (m : ℝ) * (n : ℝ) := by
      exact_mod_cast sc_arcsGQOCalls_le_of_gt hn hs0_lt_S
    have h1 : 3 * (m : ℝ) * (n : ℝ) ≤ 3 * (n : ℝ) + (15 / 4 : ℝ) * ((n : ℝ) / r) * Msc := by
      have hm' := mul_le_mul_of_nonneg_right hm_Msc hn_pos.le
      refine (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hm'
        (by norm_num : (0 : ℝ) ≤ 3)).trans_eq ?_)
      field_simp [hr0.ne']; ring
    have hs0_n : ((s0 : ℝ) + 4) * (n : ℝ) ≤ (log2n + 5) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hs0_log]) hn_pos.le
    linarith only [hg, h1, hs0_n]
  have hLO_raw : (arcsLOCalls sched τ D S : ℝ) ≤
      (16 * (L * D ^ 2 / D0) * (s0 : ℝ) ^ 2 + 8) * (n : ℝ) ^ 2 +
        12 * (L * D ^ 2 / D0) * (S : ℝ) * (n : ℝ) ^ 2 * (ΓT / (ΓT - 1)) * ΓT ^ k +
        4 * (m : ℝ) * (n : ℝ) :=
    sc_arcsLOCalls_le_of_gt_small (D := D) hn hL hτ.le hD0_pos hΓ1 sched hT hγτ hη_le hη_lt
      hs0_lt_S
  have hs0_sq := pow_le_pow_left₀ (Nat.cast_nonneg _) hs0_log 2
  have hn1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  have hΓ_ratio : ΓT / (ΓT - 1) ≤ 2 * Kτ := by
    have h1 : ΓT / (ΓT - 1) ≤ 2 / r :=
      div_le_div₀ zero_le_two hΓ2 hr0 (by linarith only [hΓ_lb])
    exact h1.trans ((mul_le_mul_of_nonneg_left hr_inv zero_le_two).trans_eq' (by ring))
  have hterm1 : (16 * (L * D ^ 2 / D0) * (s0 : ℝ) ^ 2 + 8) * (n : ℝ) ^ 2 + 4 * (n : ℝ) ≤
      (16 * (L * D ^ 2 / D0) * (log2n + 1) ^ 2 + 12) * (n : ℝ) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hs0_sq (by positivity : 0 ≤ 16 * (L * D ^ 2 / D0))
    have hmn : (16 * (L * D ^ 2 / D0) * (s0 : ℝ) ^ 2 + 8) * (n : ℝ) ^ 2 ≤
        (16 * (L * D ^ 2 / D0) * (log2n + 1) ^ 2 + 8) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hm]) (sq_nonneg (n : ℝ))
    linarith only [hmn, hn1]
  have hterm2 : 12 * (L * D ^ 2 / D0) * (S : ℝ) * (n : ℝ) ^ 2 * (ΓT / (ΓT - 1)) * ΓT ^ k ≤
      24 * c_out * L * D ^ 2 * (log2n + 2 + 5 / 4 * Kτ * Msc) * Kτ * Λsc * ((n : ℝ) / δ) := by
    have hprod1 := mul_le_mul hS_bd hΓ_ratio (by positivity) (by positivity)
    have hprod2 := mul_le_mul hprod1 hΓk_le (by positivity) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hprod2
      (by positivity : 0 ≤ 12 * (L * D ^ 2 / D0) * (n : ℝ) ^ 2)
    refine (le_of_eq (by ring)).trans (hmul.trans_eq ?_)
    field_simp [hD0_pos.ne', hn_pos.ne', hδ.ne']; ring
  have hterm3 : 4 * (k : ℝ) * (n : ℝ) ≤ 5 / 2 * c_out * D0 * Msc * Kτ * Λsc * ((n : ℝ) / δ) := by
    have h4kn : 4 * (k : ℝ) * (n : ℝ) ≤ 5 * Kτ * Msc * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hk_Kτ]) hn_pos.le
    have hmul := mul_le_mul_of_nonneg_left hfail2 (by positivity : 0 ≤ 5 * Kτ * Msc * (n : ℝ))
    have hn_1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hcomb : 5 * Kτ * Msc * (n : ℝ) * (c_out * D0 * Λsc / (2 * (n : ℝ) * δ)) ≤
        5 / 2 * c_out * D0 * Msc * Kτ * Λsc * ((n : ℝ) / δ) := by
      calc 5 * Kτ * Msc * (n : ℝ) * (c_out * D0 * Λsc / (2 * (n : ℝ) * δ))
          = 5 / 2 * c_out * D0 * Msc * Kτ * Λsc * (1 / δ) := by
              field_simp [hn_pos.ne', hδ.ne']
        _ ≤ 5 / 2 * c_out * D0 * Msc * Kτ * Λsc * ((n : ℝ) / δ) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hn_1 hδ.le) (by positivity)
    linarith only [h4kn, hmul, hcomb]
  have hm_split : 4 * (m : ℝ) * (n : ℝ) = 4 * (n : ℝ) + 4 * (k : ℝ) * (n : ℝ) := by
    rw [show m = k + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
  have hcomb_rhs :
      (16 * (L * D ^ 2 / D0) * (log2n + 1) ^ 2 + 12) * (n : ℝ) ^ 2 +
        (24 * c_out * L * D ^ 2 * (log2n + 2 + 5 / 4 * Kτ * Msc) * Kτ * Λsc * ((n : ℝ) / δ) +
          5 / 2 * c_out * D0 * Msc * Kτ * Λsc * ((n : ℝ) / δ)) =
      (16 * (L * D ^ 2 / D0) * (log2n + 1) ^ 2 + 12) * (n : ℝ) ^ 2 +
        (24 * c_out * L * D ^ 2 * (log2n + 2 + 5 / 4 * Kτ * Msc) +
          5 / 2 * c_out * D0 * Msc) * Kτ * Λsc * ((n : ℝ) / δ) := by ring
  exact ⟨hGQO, by linarith only [hLO_raw, hterm1, hterm2, hterm3, hm_split, hcomb_rhs]⟩

/-- Core parameterized stopping-epoch selection theorem (`0 < D0`) returning `S ≥ 1` with
`scObjBound ≤ δ` and explicit oracle call upper bounds in all three regimes. -/
theorem sc_coro5_core (c1 c_out : ℝ) (hc1 : 1 ≤ c1) (hcout : c1 ≤ c_out) {n : ℕ}
    (hn : 0 < n) {L τ D D0 δ ς r ΓT Kτ : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hD0 : 0 < D0) (hδ : 0 < δ) (hKτ : 0 < Kτ)
    (hr_pos : (n : ℝ) < ς → 0 < r) (hr_le : (n : ℝ) < ς → r ≤ 1 / 4)
    (hr_inv : (n : ℝ) < ς → 1 / r ≤ Kτ) (hΓ_ge : (n : ℝ) < ς → 1 + r ≤ ΓT)
    (hΓ_le : (n : ℝ) < ς → ΓT ≤ 2) (sched : ArcsSchedule) (hT : sched.T = scArcsT n)
    (hγτ : ∀ s, 0 ≤ sched.γ s ∧ sched.γ s * τ ≤ 1)
    (hη_le : ∀ s ≤ epochThreshold n, ∀ t, sched.η s t = D0 / ((s : ℝ) * (scArcsT n s : ℝ) * L))
    (hη_ge : ς ≤ (n : ℝ) → ∀ s, epochThreshold n < s → ∀ t,
      sched.η s t = (4 / 5 : ℝ) ^ (s - epochThreshold n - 1) * D0 / ((s : ℝ) * (n : ℝ) * L))
    (hη_lt : (n : ℝ) < ς → ∀ s, epochThreshold n < s → ∀ t,
      sched.η s t = (1 / ΓT) ^ (s - epochThreshold n - 1) * D0 / ((s : ℝ) * (n : ℝ) * L)) :
    let s0 := epochThreshold n
    let R := Real.log (max 1 (2 * c1 * D0 / δ))
    let Rlg := Real.log (max 2 (3 * c1 * D0 / (2 * δ)))
    let Λlg := Real.log (3 * Rlg + 3 + 32 * (c_out * D0 / ((n : ℝ) * δ)) *
      (Real.log (3 * Rlg + 3) + 3.5)) + 2
    let Mlg := Real.log (max 1 (c_out * D0 * Λlg / δ))
    let Λsc := Real.log (Real.log n / Real.log 2 + 3 + 4 * (c_out * D0 / ((n : ℝ) * δ)) *
      Kτ ^ 2 * (Real.log (Real.log n / Real.log 2 + 2) + 3.5)) + 2
    let Msc := Real.log (max 1 (c_out * D0 * Λsc / ((n : ℝ) * δ)))
    ∃ S : ℕ, 1 ≤ S ∧ scObjBound c1 c_out n ς D0 ΓT S ≤ δ ∧
      (c1 * D0 * (Real.log s0 + 2) / (2 : ℝ) ^ (s0 + 1) ≤ δ → S ≤ s0 ∧
        (arcsGQOCalls (scArcsT n) n S : ℝ) ≤ (3 * R + 5) * (n : ℝ) ∧
        (arcsLOCalls sched τ D S : ℝ) ≤ 16 * (L * D ^ 2 / D0) + 8 +
          (12 * c1 ^ 2 * L * D ^ 2 * D0 * R * (R + 2) ^ 2 +
            2 * c1 ^ 2 * D0 ^ 2 * (R + 2)) / δ ^ 2) ∧
      (δ < c1 * D0 * (Real.log s0 + 2) / (2 : ℝ) ^ (s0 + 1) → ς ≤ (n : ℝ) → s0 < S ∧
        (arcsGQOCalls (scArcsT n) n S : ℝ) ≤ (3 * Rlg + 8 + 15 * Mlg) * (n : ℝ) ∧
        (arcsLOCalls sched τ D S : ℝ) ≤
          ((16 * L * D ^ 2 * (3 * Rlg + 1) ^ 2 + 60 * c_out * L * D ^ 2 *
              (3 * Rlg + 2 + 5 * Mlg) * Λlg) * (c1 * (3 * Rlg + 2) / 2) ^ 2 * D0 +
            (20 * Mlg + 12) * (c1 * (3 * Rlg + 2) / 2) ^ 2 * D0 ^ 2) / δ ^ 2) ∧
      (δ < c1 * D0 * (Real.log s0 + 2) / (2 : ℝ) ^ (s0 + 1) → (n : ℝ) < ς → s0 < S ∧
        (arcsGQOCalls (scArcsT n) n S : ℝ) ≤
          (Real.log n / Real.log 2 + 8) * (n : ℝ) + (15 / 4 : ℝ) * ((n : ℝ) / r) * Msc ∧
        (arcsLOCalls sched τ D S : ℝ) ≤
          (16 * (L * D ^ 2 / D0) * (Real.log n / Real.log 2 + 1) ^ 2 + 12) * (n : ℝ) ^ 2 +
          (24 * c_out * L * D ^ 2 * (Real.log n / Real.log 2 + 2 + 5 / 4 * Kτ * Msc) +
            5 / 2 * c_out * D0 * Msc) * Kτ * Λsc * ((n : ℝ) / δ)) := by
  classical
  dsimp only
  set s0 := epochThreshold n; set R := Real.log (max 1 (2 * c1 * D0 / δ))
  set Rlg := Real.log (max 2 (3 * c1 * D0 / (2 * δ)))
  set Λlg := Real.log (3 * Rlg + 3 + 32 * (c_out * D0 / ((n : ℝ) * δ)) *
    (Real.log (3 * Rlg + 3) + 3.5)) + 2
  set Mlg := Real.log (max 1 (c_out * D0 * Λlg / δ))
  set Λsc := Real.log (Real.log n / Real.log 2 + 3 + 4 * (c_out * D0 / ((n : ℝ) * δ)) *
    Kτ ^ 2 * (Real.log (Real.log n / Real.log 2 + 2) + 3.5)) + 2
  set Msc := Real.log (max 1 (c_out * D0 * Λsc / ((n : ℝ) * δ)))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn; have hs0_1 : 1 ≤ s0 := epochThreshold_pos n
  have hcout_pos : 0 < c_out := lt_of_lt_of_le (by linarith) hcout
  have hex : ∃ S : ℕ, 1 ≤ S ∧ scObjBound c1 c_out n ς D0 ΓT S ≤ δ := by
    by_cases hς : ς ≤ (n : ℝ)
    · set m : ℕ := Nat.ceil (32 * c_out * D0 * ((s0 : ℝ) + 2) / ((n : ℝ) * δ)) + 1
      refine ⟨s0 + m, by omega, ?_⟩
      rw [scObjBound, ite_eq_right_iff.2 fun h ↦ by omega, ite_eq_left_iff.2 fun h ↦ (h hς).elim,
        Nat.add_sub_cancel_left]
      have hm1 : 1 ≤ m := by omega
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm1
      have hpow : (4 / 5 : ℝ) ^ m ≤ 32 / (m : ℝ) ^ 2 := by
        have h1 := five_fourths_pow_ge_sq_div_thirty_two m
        have h2 : 0 < (5 / 4 : ℝ) ^ m := by positivity
        rw [show (4 / 5 : ℝ) ^ m = ((5 / 4 : ℝ) ^ m)⁻¹ by rw [← inv_pow]; norm_num,
          inv_eq_one_div, div_le_div_iff₀ h2 (by positivity)]
        linarith
      have hlog : Real.log ((s0 + m : ℕ) : ℝ) + 2 ≤ ((s0 : ℝ) + 2) * (m : ℝ) := by
        have hlog1 : Real.log ((s0 + m : ℕ) : ℝ) ≤ (s0 : ℝ) + (m : ℝ) - 1 := by
          simpa using Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((s0 + m : ℕ) : ℝ))
        have hs0R : (1 : ℝ) ≤ s0 := by exact_mod_cast hs0_1
        have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        nlinarith
      have hm_gt : 32 * c_out * D0 * ((s0 : ℝ) + 2) / ((n : ℝ) * δ) ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (by simp [m])
      have h1 : 32 * c_out * D0 * ((s0 : ℝ) + 2) / ((n : ℝ) * (m : ℝ)) ≤ δ := by
        rw [div_le_iff₀ (by positivity)]
        have := (div_le_iff₀ (by positivity : 0 < (n : ℝ) * δ)).1 hm_gt; linarith
      calc (4 / 5 : ℝ) ^ m * (c_out * D0 * (Real.log ((s0 + m : ℕ) : ℝ) + 2) / (n : ℝ))
          ≤ (32 / (m : ℝ) ^ 2) * (c_out * D0 * (((s0 : ℝ) + 2) * (m : ℝ)) / (n : ℝ)) := by
              refine mul_le_mul hpow (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog
                (by positivity)) hn_pos.le) (by positivity) (by positivity)
        _ = 32 * c_out * D0 * ((s0 : ℝ) + 2) / ((n : ℝ) * (m : ℝ)) := by
              field_simp [hm_pos.ne', hn_pos.ne']
        _ ≤ δ := h1
    · have hς' : (n : ℝ) < ς := not_le.1 hς
      have hr0 := hr_pos hς'; have hr1 := (hr_le hς').trans (by norm_num : (1 / 4 : ℝ) ≤ 1)
      have hΓ1 := hΓ_ge hς'; have hΓ_pos : 0 < ΓT := by linarith
      set m : ℕ := Nat.ceil (4 * c_out * D0 * ((s0 : ℝ) + 2) / (r ^ 2 * (n : ℝ) * δ)) + 1
      refine ⟨s0 + m, by omega, ?_⟩
      rw [scObjBound, ite_eq_right_iff.2 fun h ↦ by omega,
        ite_eq_right_iff.2 fun h ↦ (hς h).elim, Nat.add_sub_cancel_left]
      have hm1 : 1 ≤ m := by omega
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm1
      have hpow : (1 / ΓT) ^ m ≤ 4 / ((m : ℝ) ^ 2 * r ^ 2) := by
        have h1 := (sq_mul_sq_div_four_le_pow hr0.le hr1 m).trans (pow_le_pow_left₀ (by positivity)
          hΓ1 m)
        rw [one_div, inv_pow, inv_eq_one_div, div_le_div_iff₀ (pow_pos hΓ_pos m) (by positivity)]
        linarith
      have hlog : Real.log ((s0 + m : ℕ) : ℝ) + 2 ≤ ((s0 : ℝ) + 2) * (m : ℝ) := by
        have hlog1 : Real.log ((s0 + m : ℕ) : ℝ) ≤ (s0 : ℝ) + (m : ℝ) - 1 := by
          simpa using Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((s0 + m : ℕ) : ℝ))
        have hs0R : (1 : ℝ) ≤ s0 := by exact_mod_cast hs0_1
        have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        nlinarith
      have hm_gt : 4 * c_out * D0 * ((s0 : ℝ) + 2) / (r ^ 2 * (n : ℝ) * δ) ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (by simp [m])
      have h1 : 4 * c_out * D0 * ((s0 : ℝ) + 2) / (r ^ 2 * (n : ℝ) * (m : ℝ)) ≤ δ := by
        rw [div_le_iff₀ (by positivity)]
        have := (div_le_iff₀ (by positivity : 0 < r ^ 2 * (n : ℝ) * δ)).1 hm_gt; linarith
      calc (1 / ΓT) ^ m * (c_out * D0 * (Real.log ((s0 + m : ℕ) : ℝ) + 2) / (n : ℝ))
          ≤ (4 / ((m : ℝ) ^ 2 * r ^ 2)) * (c_out * D0 * (((s0 : ℝ) + 2) * (m : ℝ)) / (n : ℝ)) :=
              mul_le_mul hpow (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog
                (by positivity)) hn_pos.le) (by positivity) (by positivity)
        _ = 4 * c_out * D0 * ((s0 : ℝ) + 2) / (r ^ 2 * (n : ℝ) * (m : ℝ)) := by
              field_simp [hm_pos.ne', hn_pos.ne', hr0.ne']
        _ ≤ δ := h1
  set S := Nat.find hex; have hS_spec := Nat.find_spec hex
  have hS1 : 1 ≤ S := hS_spec.1; have hS_bd : scObjBound c1 c_out n ς D0 ΓT S ≤ δ := hS_spec.2
  have hmin_lt : ∀ k : ℕ, 1 ≤ k → k < S → δ < scObjBound c1 c_out n ς D0 ΓT k :=
    fun k hk1 hklt ↦ by
      by_contra hle; exact absurd (Nat.find_min' hex ⟨hk1, not_lt.1 hle⟩) (not_le.2 hklt)
  refine ⟨S, hS1, hS_bd, fun hth ↦ ?_, fun hth hς ↦ ?_, fun hth hς ↦ ?_⟩
  · have hS_le : S ≤ s0 := Nat.find_min' hex ⟨hs0_1, by
      rwa [scObjBound, ite_eq_left_iff.2 fun h ↦ (h le_rfl).elim]⟩
    have hmin1 : 1 < S → δ < c1 * D0 * (Real.log (1 : ℕ) + 2) / (2 : ℝ) ^ (1 + 1) := fun h ↦ by
      have hf := hmin_lt 1 le_rfl h
      rwa [scObjBound, ite_eq_left_iff.2 fun hh ↦ (hh hs0_1).elim] at hf
    have hmin_prev : 2 ≤ S →
        δ < c1 * D0 * (Real.log ((S - 1 : ℕ) : ℝ) + 2) / (2 : ℝ) ^ (S - 1 + 1) := fun h ↦ by
      have hf := hmin_lt (S - 1) (by omega) (by omega)
      rwa [scObjBound, ite_eq_left_iff.2 fun hh ↦ (hh (by omega)).elim] at hf
    obtain ⟨hGQO, hLO⟩ := sc_coro5_warmup hc1 hn hL hτ hD0 hδ sched hT hγτ hη_le hS1 hS_le
      hmin1 hmin_prev
    exact ⟨hS_le, hGQO, hLO⟩
  · have hs0_lt_S : s0 < S := by
      by_contra hle; have hS_le := not_lt.1 hle
      have hbd := hS_bd; rw [scObjBound, ite_eq_left_iff.2 fun h ↦ (h hS_le).elim] at hbd
      linarith [scObjBound_anti_le (by linarith : 0 ≤ c1) hD0.le hS1 hS_le]
    have hpow_fail : (5 / 4 : ℝ) ^ (S - s0 - 1) ≤
        c_out * D0 * (Real.log (S : ℝ) + 2) / ((n : ℝ) * δ) :=
      sc_post_fail_pow_le (by linarith) hcout hD0 hδ hn hs0_lt_S (by norm_num) hth
        fun hprev ↦ by
          have hf := hmin_lt (S - 1) (by omega) (by omega)
          rw [scObjBound, ite_eq_right_iff.2 fun h ↦ (not_le.2 hprev h).elim,
            ite_eq_left_iff.2 fun h ↦ (h hς).elim] at hf
          rw [show (1 / (5 / 4 : ℝ) : ℝ) = 4 / 5 by norm_num,
            show S - epochThreshold n - 1 = S - 1 - epochThreshold n by omega]
          exact hf
    obtain ⟨hs0_Rlg, hn_bd⟩ := sc_post_threshold_n_bound (by linarith) hD0.le hδ hn hth
    have hRlg_nn : 0 ≤ Rlg :=
      Real.log_nonneg (by linarith [le_max_left (2 : ℝ) (3 * c1 * D0 / (2 * δ))])
    set k : ℕ := S - s0 - 1
    have hSk : S = s0 + (k + 1) := by omega
    have hk_and_log : (k : ℝ) ≤ 1 + 32 * (c_out * D0 / ((n : ℝ) * δ)) *
          (Real.log (3 * Rlg + 3) + 3.5) ∧ Real.log (S : ℝ) + 2 ≤ Λlg := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk1
      · have hS_le : (S : ℝ) ≤ 3 * Rlg + 3 := by
          have hSk' : (S : ℝ) = (s0 : ℝ) + 1 := by rw [hSk, hk0]; push_cast; ring
          linarith
        have hlog_nn : 0 ≤ Real.log (3 * Rlg + 3) + 3.5 := by
          linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 3 * Rlg + 3)]
        have hrhs_nn : 0 ≤ 32 * (c_out * D0 / ((n : ℝ) * δ)) *
            (Real.log (3 * Rlg + 3) + 3.5) := by positivity
        refine ⟨by rw [hk0, Nat.cast_zero]; linarith, ?_⟩
        dsimp only [Λlg]
        linarith [Real.log_le_log (Nat.cast_pos.2 hS1) (by linarith : (S : ℝ) ≤ 3 * Rlg + 3 +
          32 * (c_out * D0 / ((n : ℝ) * δ)) * (Real.log (3 * Rlg + 3) + 3.5))]
      · have hquad : (k : ℝ) ^ 2 ≤ (32 * (c_out * D0 / ((n : ℝ) * δ))) *
            (Real.log ((s0 + (k + 1) : ℕ) : ℝ) + 2) := by
          have hsq := five_fourths_pow_ge_sq_div_thirty_two k
          have hpow' : (5 / 4 : ℝ) ^ k ≤ (c_out * D0 / ((n : ℝ) * δ)) *
              (Real.log ((s0 + (k + 1) : ℕ) : ℝ) + 2) := by
            rw [← hSk]; exact hpow_fail.trans_eq (by ring)
          have h32 : (k : ℝ) ^ 2 ≤ 32 * ((c_out * D0 / ((n : ℝ) * δ)) *
              (Real.log ((s0 + (k + 1) : ℕ) : ℝ) + 2)) := by linarith
          exact h32.trans_eq (by ring)
        have hql := sc_log_quad_S_bound (by positivity) hs0_1 hk1
          (by linarith : (s0 : ℝ) ≤ 3 * Rlg + 1) hquad
        rw [← hSk] at hql
        have hlog23 : Real.log (3 * Rlg + 2) ≤ Real.log (3 * Rlg + 3) :=
          Real.log_le_log (by linarith) (by linarith)
        have hmul_23 : 32 * (c_out * D0 / ((n : ℝ) * δ)) * (Real.log (3 * Rlg + 2) + 3.5) ≤
            32 * (c_out * D0 / ((n : ℝ) * δ)) * (Real.log (3 * Rlg + 3) + 3.5) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hlog_Λ : Real.log (3 * Rlg + 3 + 32 * (c_out * D0 / ((n : ℝ) * δ)) *
              (Real.log (3 * Rlg + 2) + 3.5)) ≤
            Real.log (3 * Rlg + 3 + 32 * (c_out * D0 / ((n : ℝ) * δ)) *
              (Real.log (3 * Rlg + 3) + 3.5)) :=
          Real.log_le_log (by
            have : 0 ≤ Real.log (3 * Rlg + 2) := Real.log_nonneg (by linarith)
            have : 0 ≤ 32 * (c_out * D0 / ((n : ℝ) * δ)) * (Real.log (3 * Rlg + 2) + 3.5) := by
              positivity
            linarith) (by linarith)
        rw [show 3 * Rlg + 1 + 2 = 3 * Rlg + 3 by ring,
          show 3 * Rlg + 1 + 1 = 3 * Rlg + 2 by ring] at hql
        dsimp only [Λlg]; exact ⟨by linarith [hql.1], by linarith [hql.2]⟩
    have hpow_Λ : (5 / 4 : ℝ) ^ k ≤ c_out * D0 * Λlg / ((n : ℝ) * δ) :=
      hpow_fail.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk_and_log.2 (by positivity)) (by positivity))
    have hΛlg_nn : 0 ≤ Λlg := by
      dsimp only [Λlg]; linarith [Real.log_nonneg (by
        have : 0 ≤ 32 * (c_out * D0 / ((n : ℝ) * δ)) * (Real.log (3 * Rlg + 3) + 3.5) := by
          have : 0 ≤ Real.log (3 * Rlg + 3) := Real.log_nonneg (by linarith)
          positivity
        linarith : (1 : ℝ) ≤ 3 * Rlg + 3 + 32 * (c_out * D0 / ((n : ℝ) * δ)) *
          (Real.log (3 * Rlg + 3) + 3.5))]
    have hpow_M : (5 / 4 : ℝ) ^ k ≤ max 1 (c_out * D0 * Λlg / δ) := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hdiv : c_out * D0 * Λlg / ((n : ℝ) * δ) ≤ c_out * D0 * Λlg / δ :=
        div_le_div_of_nonneg_left (by positivity) hδ (by nlinarith)
      exact hpow_Λ.trans (hdiv.trans (le_max_right _ _))
    have hk_Mlg : (k : ℝ) ≤ 5 * Mlg := by
      have hl := Real.log_le_log (by positivity : 0 < (5 / 4 : ℝ) ^ k) hpow_M
      rw [Real.log_pow] at hl
      have h15 := mul_le_mul_of_nonneg_left one_fifth_le_log_five_fourths (Nat.cast_nonneg k)
      dsimp only [Mlg]; linarith
    have hMlg_nn : 0 ≤ Mlg := Real.log_nonneg (le_max_left _ _)
    have hS_Mlg : (S : ℝ) ≤ 3 * Rlg + 2 + 5 * Mlg := by
      have : (S : ℝ) = (s0 : ℝ) + (k : ℝ) + 1 := by rw [hSk]; push_cast; ring
      linarith
    obtain ⟨hGQO, hLO⟩ := sc_coro5_large hc1 hcout_pos hn hs0_lt_S hL hτ hD0 hδ hRlg_nn
      hΛlg_nn hMlg_nn hs0_Rlg hn_bd hpow_Λ hk_Mlg hS_Mlg sched hT hγτ hη_le (hη_ge hς)
    exact ⟨hs0_lt_S, hGQO, hLO⟩
  · have hς_not : ¬ ς ≤ (n : ℝ) := not_le.2 hς
    have hs0_lt_S : s0 < S := by
      by_contra hle; have hS_le := not_lt.1 hle
      have hbd := hS_bd; rw [scObjBound, ite_eq_left_iff.2 fun h ↦ (h hS_le).elim] at hbd
      linarith [scObjBound_anti_le (by linarith : 0 ≤ c1) hD0.le hS1 hS_le]
    have hr0 := hr_pos hς; have hr_le' := hr_le hς; have hr1 : r ≤ 1 := hr_le'.trans (by norm_num)
    have hr_inv' := hr_inv hς; have hΓ1 := hΓ_ge hς; have hΓ2 := hΓ_le hς
    have hpow_fail : ΓT ^ (S - s0 - 1) ≤ c_out * D0 * (Real.log (S : ℝ) + 2) / ((n : ℝ) * δ) :=
      sc_post_fail_pow_le (by linarith) hcout hD0 hδ hn hs0_lt_S (by linarith) hth
        fun hprev ↦ by
          have hf := hmin_lt (S - 1) (by omega) (by omega)
          rw [scObjBound, ite_eq_right_iff.2 fun h ↦ (not_le.2 hprev h).elim,
            ite_eq_right_iff.2 fun h ↦ (hς_not h).elim] at hf
          rw [show S - epochThreshold n - 1 = S - 1 - epochThreshold n by omega]; exact hf
    set k : ℕ := S - s0 - 1
    have hSk : S = s0 + (k + 1) := by omega
    have hs0_log := epochThreshold_le_log hn
    have hlog_S_le : Real.log (S : ℝ) + 2 ≤ Λsc := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk1
      · have hS_le : (S : ℝ) ≤ Real.log n / Real.log 2 + 2 := by
          have : (S : ℝ) = (s0 : ℝ) + 1 := by rw [hSk, hk0]; push_cast; ring
          linarith
        have hlog_nn : 0 ≤ Real.log (Real.log n / Real.log 2 + 2) + 3.5 := by
          have : 0 ≤ Real.log n / Real.log 2 := div_nonneg
            (Real.log_nonneg (by exact_mod_cast hn)) (Real.log_pos one_lt_two).le
          linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Real.log n / Real.log 2 + 2)]
        have hrhs_nn : 0 ≤ 4 * (c_out * D0 / ((n : ℝ) * δ)) * Kτ ^ 2 *
            (Real.log (Real.log n / Real.log 2 + 2) + 3.5) := by positivity
        dsimp only [Λsc]
        linarith [Real.log_le_log (Nat.cast_pos.2 hS1) (by linarith : (S : ℝ) ≤
          Real.log n / Real.log 2 + 3 + 4 * (c_out * D0 / ((n : ℝ) * δ)) * Kτ ^ 2 *
            (Real.log (Real.log n / Real.log 2 + 2) + 3.5))]
      · have hquad : (k : ℝ) ^ 2 ≤ (4 * (c_out * D0 / ((n : ℝ) * δ)) * Kτ ^ 2) *
            (Real.log ((s0 + (k + 1) : ℕ) : ℝ) + 2) := by
          have h1r : (1 + r) ^ k ≤ ΓT ^ k := pow_le_pow_left₀ (by positivity) hΓ1 k
          have hsq := (sq_mul_sq_div_four_le_pow hr0.le hr1 k).trans (h1r.trans hpow_fail)
          rw [hSk] at hsq
          have hdiv_K : 4 / r ^ 2 ≤ 4 * Kτ ^ 2 := by
            have hsq1 : 1 / r ^ 2 ≤ Kτ ^ 2 := by
              simpa [div_pow, one_pow] using pow_le_pow_left₀ (by positivity) hr_inv' 2
            rw [div_eq_mul_one_div]; linarith
          have hcomb : (k : ℝ) ^ 2 = (4 / r ^ 2) * ((k : ℝ) ^ 2 * r ^ 2 / 4) := by
            field_simp [hr0.ne']
          have hm := mul_le_mul hdiv_K hsq (by positivity) (by positivity)
          rw [← hcomb] at hm; exact hm.trans_eq (by ring)
        have hql := sc_log_quad_S_bound (by positivity) hs0_1 hk1 hs0_log hquad
        rw [← hSk] at hql
        simpa only [Λsc, show Real.log n / Real.log 2 + 1 + 2 = Real.log n / Real.log 2 + 3 by ring,
          show Real.log n / Real.log 2 + 1 + 1 = Real.log n / Real.log 2 + 2 by ring] using hql.2
    have hΓk_le : ΓT ^ k ≤ c_out * D0 * Λsc / ((n : ℝ) * δ) :=
      hpow_fail.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog_S_le (by positivity)) (by positivity))
    have h1r_le : (1 + r) ^ k ≤ max 1 (c_out * D0 * Λsc / ((n : ℝ) * δ)) :=
      (pow_le_pow_left₀ (by positivity) hΓ1 k).trans (hΓk_le.trans (le_max_right _ _))
    have hk_Msc : (k : ℝ) ≤ (5 / (4 * r)) * Msc := by
      have hl := Real.log_le_log (by positivity : 0 < (1 + r) ^ k) h1r_le
      rw [Real.log_pow] at hl
      have h45 := mul_le_mul_of_nonneg_left (four_fifths_mul_le_log_one_add hr0.le hr_le')
        (Nat.cast_nonneg k)
      have hmul : (k : ℝ) * (4 * r) ≤ 5 * Msc := by dsimp only [Msc]; linarith
      exact ((le_div_iff₀ (by positivity : 0 < 4 * r)).2 hmul).trans_eq (by ring)
    have hMsc_nn : 0 ≤ Msc := Real.log_nonneg (le_max_left _ _)
    have hk_Kτ : (k : ℝ) ≤ 5 / 4 * Kτ * Msc := by
      have h2 := mul_le_mul_of_nonneg_left hr_inv' (by norm_num : (0 : ℝ) ≤ 5 / 4)
      have h3 := mul_le_mul_of_nonneg_right h2 hMsc_nn
      nlinarith [show 5 / (4 * r) = 5 / 4 * (1 / r) by ring]
    have hS_bd : (S : ℝ) ≤ Real.log n / Real.log 2 + 2 + 5 / 4 * Kτ * Msc := by
      have hS_eq : (S : ℝ) = (s0 : ℝ) + (k : ℝ) + 1 := by rw [hSk]; push_cast; ring
      linarith
    have hΛ_ge2 : 2 ≤ Λsc := by
      dsimp only [Λsc]
      have hln : 0 ≤ Real.log n / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Real.log_pos one_lt_two).le
      have hln2 : 0 ≤ Real.log (Real.log n / Real.log 2 + 2) := Real.log_nonneg (by linarith)
      have hnn : 0 ≤ 4 * (c_out * D0 / ((n : ℝ) * δ)) * Kτ ^ 2 *
          (Real.log (Real.log n / Real.log 2 + 2) + 3.5) := by positivity
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Real.log n / Real.log 2 + 3 +
        4 * (c_out * D0 / ((n : ℝ) * δ)) * Kτ ^ 2 *
          (Real.log (Real.log n / Real.log 2 + 2) + 3.5))]
    have hfail2 : 1 ≤ c_out * D0 * Λsc / (2 * (n : ℝ) * δ) := by
      have h1 := (lt_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ (s0 + 1))).1 hth
      have h2n_pow : 2 * (n : ℝ) ≤ (2 : ℝ) ^ (s0 + 1) := by
        have := nat_le_two_pow_epochThreshold n; rw [pow_succ]; linarith
      have h2 : 2 * (n : ℝ) * δ ≤ (2 : ℝ) ^ (s0 + 1) * δ :=
        mul_le_mul_of_nonneg_right h2n_pow hδ.le
      have hfail1 : 1 ≤ c1 * D0 * (Real.log (s0 : ℝ) + 2) / (2 * (n : ℝ) * δ) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hlog_s0 : Real.log (s0 : ℝ) + 2 ≤ Λsc := by
        have h1' : Real.log (s0 : ℝ) ≤ Real.log (S : ℝ) :=
          Real.log_le_log (Nat.cast_pos.2 hs0_1) (Nat.cast_le.2 hs0_lt_S.le)
        linarith
      have hc_le : c1 * D0 * (Real.log (s0 : ℝ) + 2) ≤ c_out * D0 * Λsc :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcout hD0.le) hlog_s0
          (by linarith [Real.log_nonneg (by exact_mod_cast hs0_1 : (1 : ℝ) ≤ s0)])
          (by positivity)
      exact hfail1.trans (div_le_div_of_nonneg_right hc_le (by positivity))
    obtain ⟨hGQO, hLO⟩ := sc_coro5_small hcout_pos hn hs0_lt_S hL hτ hD0 hδ hr0 hr_inv'
      hΓ1 hΓ2 hKτ
      (div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Real.log_pos one_lt_two).le)
      hΛ_ge2 hMsc_nn hs0_log hΓk_le hk_Msc hk_Kτ hS_bd hfail2 sched hT hγτ hη_le
      (hη_lt hς)
    exact ⟨hs0_lt_S, hGQO, hLO⟩

end ComplexityCore

end Papers.arxiv_2109_08858
