module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Viska Wei, Samson Zhou,
   "Symmetric Norm Estimation and Regression on Sliding Windows", arXiv:2109.01635,
   https://arxiv.org/abs/2109.01635. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01635.SymmetricNorms
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space Complexity of Universal Sliding-Window Symmetric Norm Estimation (`arXiv:2109.01635`)

Companion module to `Papers.arxiv_2109_01635.SymmetricNorms` proving the
`Cslib.Streaming.Randomized.SpaceLE` bit-space bounds for **Theorem `thm:sym:universal`**
(`main.tex:282-285`) and **Theorem `thm:sym:norm`** (`main.tex:255-258`):

- `Papers.arxiv_2109_01635.spaceLE_universalSymNorm_cap`: exact `SpaceLE` from product of
  `hhStateCap` across `(symLMax + 1) * symR` masked heavy-hitter instances.
- `Papers.arxiv_2109_01635.spaceLE_universalSymNorm`: explicit `S * poly(1 / ε, log (m + n))`
  working state-space bound (`O(S * (max 1 (1 / ε)) ^ 16 * (log (m + n)) ^ 9)` bits).
- `Papers.arxiv_2109_01635.spaceLE_symNorm`: `(mmc ℓ) ^ 2 * poly(1 / ε, log (m + n))` space
  bound for **Theorem `thm:sym:norm`**.
-/

public section

namespace Papers.arxiv_2109_01635

open Cslib.Streaming Finset
open scoped BigOperators

/-- Exact product-state `SpaceLE` bound for `universalSymNorm`: any `b` with
`hhStateCap ^ ((L_max + 1) * R) ≤ 2 ^ b` bounds the working state memory of `universalSymNorm`. -/
theorem spaceLE_universalSymNorm_cap {n W m b : ℕ} {ε S : ℝ} (hm : 1 ≤ m) (hε : 0 < ε)
    (hb : (hhStateCap n m (1 / 2) (symNu ε) (symRhh n m ε S) (symKams m) (symKT m)
      (symKH m ε) (symKcnt m ε)) ^ ((symLMax n m ε S + 1) * symR n m ε S) ≤ 2 ^ b) :
    (universalSymNorm n W m ε S).SpaceLE m b := by
  classical
  intro A hA
  rw [universalSymNorm_eq, PMF.support_map] at hA
  obtain ⟨ω, -, rfl⟩ := hA
  obtain ⟨hν_pos, _, _, _⟩ := symNu_bounds hε
  have hKcnt : (m : ℝ) < (1 + symNu ε / 4) ^ symKcnt m ε := by
    rw [symKcnt_eq]
    exact nat_pow_gt_of_ceil_log (by linarith) (Nat.cast_pos.mpr hm)
  have hex : ∀ (h : Fin (symLMax n m ε S + 1)) (r : Fin (symR n m ε S)),
      ∃ T : Finset (HHState n (symNu ε) (1 / 2) (symRhh n m ε S)),
        (∀ s : List (Fin n), s.length ≤ m →
          (slidingWindowHHAlgMasked n W (1 / 2) (symNu ε) (symRhh n m ε S) (symKams m) (symKT m)
            (symKH m ε) (symMask n m ε S h (ω.nisan h r)) (ω.hh h r).val).state s ∈ T) ∧
        T.card ≤ hhStateCap n m (1 / 2) (symNu ε) (symRhh n m ε S) (symKams m) (symKT m)
          (symKH m ε) (symKcnt m ε) :=
    fun h r ↦ exists_finset_reachable_hhMasked (W := W) (K_ams := symKams m) (K_T := symKT m)
      (K_H := symKH m ε) hν_pos hKcnt (symMask n m ε S h (ω.nisan h r)) (ω.hh h r).val
  let T (h : Fin (symLMax n m ε S + 1)) (r : Fin (symR n m ε S)) := Classical.choose (hex h r)
  have hT_mem : ∀ h r s, s.length ≤ m →
      (slidingWindowHHAlgMasked n W (1 / 2) (symNu ε) (symRhh n m ε S) (symKams m) (symKT m)
        (symKH m ε) (symMask n m ε S h (ω.nisan h r)) (ω.hh h r).val).state s ∈ T h r :=
    fun h r ↦ (Classical.choose_spec (hex h r)).1
  have hT_card : ∀ h r, (T h r).card ≤ hhStateCap n m (1 / 2) (symNu ε) (symRhh n m ε S)
      (symKams m) (symKT m) (symKH m ε) (symKcnt m ε) :=
    fun h r ↦ (Classical.choose_spec (hex h r)).2
  let Tall : Finset (UniversalSymState n m ε S) :=
    Fintype.piFinset fun h ↦ Fintype.piFinset fun r ↦ T h r
  refine Algorithm.spaceLE_of_subset_finset (T := Tall) ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    simp only [Finset.mem_coe, Tall, Fintype.mem_piFinset]
    intro h r
    rw [state_universalSymNormAlg]
    exact hT_mem h r s hs
  · have hcard : Tall.card ≤
        (hhStateCap n m (1 / 2) (symNu ε) (symRhh n m ε S) (symKams m) (symKT m)
          (symKH m ε) (symKcnt m ε)) ^ ((symLMax n m ε S + 1) * symR n m ε S) := by
      simp only [Tall, Fintype.card_piFinset]
      calc ∏ h : Fin (symLMax n m ε S + 1), ∏ r : Fin (symR n m ε S), (T h r).card
          ≤ ∏ _h : Fin (symLMax n m ε S + 1), ∏ _r : Fin (symR n m ε S),
              hhStateCap n m (1 / 2) (symNu ε) (symRhh n m ε S) (symKams m) (symKT m)
                (symKH m ε) (symKcnt m ε) :=
            Finset.prod_le_prod fun h _ ↦ Finset.prod_le_prod fun r _ ↦ hT_card h r
        _ = (hhStateCap n m (1 / 2) (symNu ε) (symRhh n m ε S) (symKams m) (symKT m)
              (symKH m ε) (symKcnt m ε)) ^ ((symLMax n m ε S + 1) * symR n m ε S) := by
            simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    exact hcard.trans hb

/-! ### Explicit polynomial upper bounds on parameters -/

private theorem log_le_self_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  linarith [Real.log_le_sub_one_of_pos hx]

private theorem one_le_log_mn {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    1 ≤ Real.log ((m : ℝ) + (n : ℝ)) := by
  have h3 : (3 : ℝ) ≤ (m : ℝ) + (n : ℝ) := by
    have h1 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog : 1 ≤ Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) he.le
  exact hlog.trans (Real.log_le_log (by norm_num) h3)

private theorem inv_symEps0_eq {ε : ℝ} (hε : 0 < ε) :
    (symEps0 ε)⁻¹ = 2 * max 1 (1 / ε) := by
  rw [symEps0_eq]
  by_cases h1 : ε ≤ 1
  · have hmin : min (ε / 2) (1 / 2) = ε / 2 := min_eq_left (by linarith)
    have hmax : max 1 (1 / ε) = 1 / ε := max_eq_right ((one_le_div hε).mpr h1)
    rw [hmin, hmax]; field_simp [hε.ne']
  · push Not at h1
    have hmin : min (ε / 2) (1 / 2) = 1 / 2 := min_eq_right (by linarith)
    have hmax : max 1 (1 / ε) = 1 := max_eq_left ((div_le_one hε).mpr h1.le)
    rw [hmin, hmax]; norm_num

private theorem pow_clog_two_le (k : ℕ) (hk : 1 ≤ k) : 2 ^ Nat.clog 2 k ≤ 2 * k := by
  by_cases hk1 : k = 1
  · subst hk1; simp
  · have hpos : 1 ≤ Nat.clog 2 k := by
      by_contra h0
      have hc0 : Nat.clog 2 k = 0 := by omega
      have := Nat.le_pow_clog one_lt_two k
      rw [hc0, pow_zero] at this; omega
    have hlt : 2 ^ (Nat.clog 2 k - 1) < k := by
      have hnot : ¬ k ≤ 2 ^ (Nat.clog 2 k - 1) := by
        intro hle
        have hclog : Nat.clog 2 k ≤ Nat.clog 2 k - 1 :=
          (Nat.clog_le_iff_le_pow one_lt_two).mpr hle
        omega
      omega
    have hpow : 2 ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    omega

private theorem log_ten_le_three : Real.log 10 ≤ 3 := by
  have h : (10 : ℝ) ≤ Real.exp 3 := by
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have h2 : (2.7 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 3
    linarith [show (10 : ℝ) ≤ (2.7 : ℝ) ^ 3 by norm_num]
  have hlog := Real.log_le_log (by norm_num) h
  rwa [Real.log_exp] at hlog

private theorem ceil_le_of_le {x B : ℝ} (hB : 0 ≤ B) (hx : x ≤ B) :
    (Nat.ceil x : ℝ) ≤ B + 1 := by
  by_cases hx0 : 0 ≤ x
  · linarith [Nat.ceil_lt_add_one hx0]
  · have h0 : Nat.ceil x = 0 := Nat.ceil_eq_zero.mpr (le_of_not_ge hx0)
    rw [h0, Nat.cast_zero]; linarith

private theorem symParams_poly_bounds_core {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {ε S : ℝ}
    (hε : 0 < ε) (hS : 1 ≤ S) :
    let E := max 1 (1 / ε)
    let L := Real.log ((m : ℝ) + (n : ℝ))
    (symK m ε : ℝ) ≤ 260 * E * L ∧
    (symLMax n m ε S + 1 : ℝ) ≤ 100 * E * L ∧
    (symR n m ε S : ℝ) ≤ 10 ^ 25 * S * E ^ 9 * L ^ 5 ∧
    (symR n m ε S : ℝ) ≤ 10 ^ 25 * ((m : ℝ) + (n : ℝ)) ^ 2 * E ^ 9 * L ^ 5 ∧
    (symNu ε)⁻¹ ≤ 50000 * E ^ 2 := by
  set E : ℝ := max 1 (1 / ε)
  set L : ℝ := Real.log ((m : ℝ) + (n : ℝ))
  have hE1 : 1 ≤ E := le_max_left 1 _
  have hL1 : 1 ≤ L := one_le_log_mn hn hm
  have hinv_ε0 : (symEps0 ε)⁻¹ = 2 * E := inv_symEps0_eq hε
  obtain ⟨hε0_pos, hε0_half, _⟩ := symEps0_bounds hε
  obtain ⟨hα1, _, _⟩ := symAlpha_bounds hε
  obtain ⟨hQ1, _, hQ_le⟩ := symQ_bounds hε
  obtain ⟨hK2, _, _⟩ := symK_bounds hm hε
  obtain ⟨hν_pos, hν_le, _, hν_ge⟩ := symNu_bounds hε
  obtain ⟨hβeff_pos, _⟩ := symBetaEff_bounds hn hm hε hS
  obtain ⟨hθ_pos, _, _⟩ := symTheta_bounds hn hm hε hS
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using log_one_add_ge_half zero_le_one le_rfl
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmn_pos : (0 : ℝ) < (m : ℝ) + (n : ℝ) := by positivity
  have hlog2m : Real.log (2 * (m : ℝ)) ≤ 2 * L := by
    have hle : 2 * (m : ℝ) ≤ ((m : ℝ) + (n : ℝ)) ^ 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    have h := Real.log_le_log (by positivity) hle
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hlog9n : Real.log (9 * (n : ℝ)) ≤ 3 * L := by
    have hle : 9 * (n : ℝ) ≤ ((m : ℝ) + (n : ℝ)) ^ 3 := by
      have h1 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h3 : (n : ℝ) + 1 ≤ (m : ℝ) + (n : ℝ) := by linarith
      have h4 : ((n : ℝ) + 1) ^ 3 ≤ ((m : ℝ) + (n : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by linarith) h3 3
      have h5 : 9 * (n : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by
        nlinarith [sq_nonneg ((n : ℝ) - 2)]
      linarith
    have h := Real.log_le_log (by positivity) hle
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  -- 1. `symK`:
  have hK_le : (symK m ε : ℝ) ≤ 260 * E * L := by
    have hlogα : symEps0 ε / 32 ≤ Real.log (symAlpha ε) := by
      have := log_one_add_ge_half (show 0 ≤ symEps0 ε / 16 by positivity) (by linarith)
      rw [symAlpha_eq]; linarith
    have hdiv : Real.log (2 * (m : ℝ)) / Real.log (symAlpha ε) ≤ 128 * E * L := by
      rw [div_le_iff₀ (Real.log_pos hα1)]
      have h1 : 128 * E * L * (symEps0 ε / 32) = 2 * L := by
        have hmul : E * symEps0 ε = 1 / 2 := by
          have := mul_inv_cancel₀ hε0_pos.ne'
          rw [hinv_ε0] at this; linarith
        rw [show 128 * E * L * (symEps0 ε / 32) = 4 * (E * symEps0 ε) * L by ring, hmul]; ring
      have h2 := mul_le_mul_of_nonneg_left hlogα (show 0 ≤ 128 * E * L by positivity)
      linarith
    have hc := ceil_le_of_le (show 0 ≤ 128 * E * L by positivity) hdiv
    rw [symK_eq]; push_cast
    nlinarith [show (1 : ℝ) ≤ E * L by nlinarith]
  -- 2. `symQ` and `symNu⁻¹`:
  have hQ_ub : (symQ ε : ℝ) ≤ 194 * E := by
    have h1 : 96 / symEps0 ε = 192 * E := by rw [div_eq_mul_inv, hinv_ε0]; ring
    linarith
  have hinv_ν : (symNu ε)⁻¹ ≤ 50000 * E ^ 2 := by
    rw [inv_le_iff_one_le_mul₀' hν_pos]
    have h1 : 1 ≤ 50000 * E ^ 2 * (symEps0 ε / (128 * (symQ ε : ℝ))) := by
      have hQpos : (0 : ℝ) < (symQ ε : ℝ) := Nat.cast_pos.mpr hQ1
      rw [mul_div_assoc', one_le_div (by positivity)]
      have hmul : E * symEps0 ε = 1 / 2 := by
        have := mul_inv_cancel₀ hε0_pos.ne'
        rw [hinv_ε0] at this; linarith
      have h2 : 50000 * E ^ 2 * symEps0 ε = 25000 * E := by
        calc 50000 * E ^ 2 * symEps0 ε = 50000 * E * (E * symEps0 ε) := by ring
          _ = 25000 * E := by rw [hmul]; ring
      linarith [show 128 * (symQ ε : ℝ) ≤ 24832 * E by linarith]
    rw [mul_comm]
    exact h1.trans (mul_le_mul_of_nonneg_left hν_ge (by positivity))
  -- 3. `symSeff` bounds and `symTheta⁻¹`:
  have hSeff_le_S : symSeff n S ≤ S := min_le_left _ _
  have hSeff_le_mn2 : symSeff n S ≤ ((m : ℝ) + (n : ℝ)) ^ 2 :=
    (min_le_right _ _).trans (pow_le_pow_left₀ hn_pos.le (by linarith) 2)
  have hSeff_ge1 : 1 ≤ symSeff n S :=
    le_min hS (by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hn2])
  have hinv_θ : (symTheta n m ε S)⁻¹ ≤ 10 ^ 16 * symSeff n S * E ^ 6 * L ^ 4 := by
    have hβ_inv : (symBetaEff n m ε S)⁻¹ ≤ 10 ^ 13 * symSeff n S * E ^ 5 * L ^ 4 := by
      rw [symBetaEff_eq, symBeta0_eq]
      rw [inv_div]
      have h1 : 144 * symSeff n S * (symK m ε : ℝ) * Real.log (9 * (n : ℝ)) /
          (symEps0 ε / (8 * (symK m ε : ℝ)) / 2) ^ 2 =
          36864 * symSeff n S * (symK m ε : ℝ) ^ 3 * Real.log (9 * (n : ℝ)) *
            ((symEps0 ε)⁻¹) ^ 2 := by
        have hKpos : (0 : ℝ) < (symK m ε : ℝ) := by exact_mod_cast (by omega : 0 < symK m ε)
        field_simp [hε0_pos.ne', hKpos.ne']
        ring
      rw [h1, hinv_ε0]
      have hK3 : (symK m ε : ℝ) ^ 3 ≤ (260 * E * L) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le 3
      have hprod : 36864 * symSeff n S * (symK m ε : ℝ) ^ 3 * Real.log (9 * (n : ℝ)) *
          (2 * E) ^ 2 ≤
          36864 * symSeff n S * (260 * E * L) ^ 3 * (3 * L) * (2 * E) ^ 2 := by
        have hlog_nn : 0 ≤ Real.log (9 * (n : ℝ)) :=
          (show (0 : ℝ) ≤ 2 by norm_num).trans (two_lt_log_nine_mul (by omega)).le
        gcongr
      calc 36864 * symSeff n S * (symK m ε : ℝ) ^ 3 * Real.log (9 * (n : ℝ)) * (2 * E) ^ 2
          ≤ 36864 * symSeff n S * (260 * E * L) ^ 3 * (3 * L) * (2 * E) ^ 2 := hprod
        _ = 7775059968000 * symSeff n S * E ^ 5 * L ^ 4 := by ring
        _ ≤ 10 ^ 13 * symSeff n S * E ^ 5 * L ^ 4 := by
            have hnn : 0 ≤ symSeff n S * E ^ 5 * L ^ 4 := by positivity
            linarith only [hnn]
    have hδβ_inv : (symDeltaSub ε * symBetaEff n m ε S)⁻¹ ≤
        10 ^ 16 * symSeff n S * E ^ 6 * L ^ 4 := by
      rw [mul_inv, show (symDeltaSub ε)⁻¹ = 128 * E by
        rw [symDeltaSub_eq, inv_div, div_eq_mul_inv, hinv_ε0]; ring]
      have h1 := mul_le_mul_of_nonneg_left hβ_inv (show 0 ≤ 128 * E by positivity)
      have h2 : 128 * E * (10 ^ 13 * symSeff n S * E ^ 5 * L ^ 4) =
          128 * 10 ^ 13 * symSeff n S * E ^ 6 * L ^ 4 := by ring
      have hnn : 0 ≤ symSeff n S * E ^ 6 * L ^ 4 := by positivity
      linarith only [h1, h2, hnn]
    rw [symTheta_eq]
    by_cases hle : (1 / 4 : ℝ) ≤ symDeltaSub ε * symBetaEff n m ε S
    · rw [min_eq_left hle]
      have hge1 : 1 ≤ symSeff n S * E ^ 6 * L ^ 4 := by
        have hE6 : 1 ≤ E ^ 6 := one_le_pow₀ hE1
        have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL1
        have h1 : 1 ≤ symSeff n S * E ^ 6 := one_le_mul_of_one_le_of_one_le hSeff_ge1 hE6
        exact one_le_mul_of_one_le_of_one_le h1 hL4
      norm_num; linarith only [hge1]
    · rw [min_eq_right (le_of_not_ge hle)]
      exact hδβ_inv
  -- 4. `symLMax + 1`:
  have hLmax_le : (symLMax n m ε S + 1 : ℝ) ≤ 100 * E * L := by
    have harg : (n : ℝ) / symTheta n m ε S ≤
        10 ^ 16 * ((m : ℝ) + (n : ℝ)) ^ 3 * E ^ 6 * L ^ 4 := by
      rw [div_eq_mul_inv]
      have h1 := mul_le_mul_of_nonneg_left hinv_θ hn_pos.le
      have h2 : (n : ℝ) * symSeff n S ≤ ((m : ℝ) + (n : ℝ)) ^ 3 := by
        have hnm : (n : ℝ) ≤ (m : ℝ) + (n : ℝ) := by linarith
        have := mul_le_mul hnm hSeff_le_mn2 (by positivity) (by positivity)
        have hmul_eq : ((m : ℝ) + (n : ℝ)) * ((m : ℝ) + (n : ℝ)) ^ 2 =
            ((m : ℝ) + (n : ℝ)) ^ 3 := by ring
        linarith
      calc (n : ℝ) * (symTheta n m ε S)⁻¹
          ≤ (n : ℝ) * (10 ^ 16 * symSeff n S * E ^ 6 * L ^ 4) := h1
        _ = 10 ^ 16 * ((n : ℝ) * symSeff n S) * E ^ 6 * L ^ 4 := by ring
        _ ≤ 10 ^ 16 * ((m : ℝ) + (n : ℝ)) ^ 3 * E ^ 6 * L ^ 4 := by gcongr
    have hlog_arg : Real.log ((n : ℝ) / symTheta n m ε S) ≤ 48 * E * L := by
      have h1 := Real.log_le_log (by positivity) harg
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at h1
      have hlogE : Real.log E ≤ E := log_le_self_of_pos (by positivity)
      have hlogL : Real.log L ≤ L := log_le_self_of_pos (by positivity)
      have h10 := log_ten_le_three
      have hEL : 1 ≤ E * L := one_le_mul_of_one_le_of_one_le hE1 hL1
      have hE_le : E ≤ E * L := le_mul_of_one_le_right (by positivity) hL1
      have hL_le : L ≤ E * L := le_mul_of_one_le_left (by positivity) hE1
      push_cast at h1
      have hlog10' : Real.log 10 ≤ 5 / 2 := by
        have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have he5 : (10 : ℝ) ^ 2 ≤ Real.exp 5 := by
          have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h5]
          have hpow : (2.7 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he1.le 5
          linarith only [hpow, show (10 : ℝ) ^ 2 ≤ (2.7 : ℝ) ^ 5 by norm_num]
        have h := Real.log_le_log (by norm_num) he5
        rw [Real.log_pow, Real.log_exp] at h
        push_cast at h; linarith only [h]
      have hlogL' : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have hlogE' : Real.log E ≤ E - 1 := Real.log_le_sub_one_of_pos (by positivity)
      linarith only [h1, hlog10', hlogL', hlogE', hEL, hE_le, hL_le]
    have hdiv : Real.log ((n : ℝ) / symTheta n m ε S) / Real.log 2 ≤ 96 * E * L := by
      rw [div_le_iff₀ (by linarith only [hlog2])]
      have h1 := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ 96 * E * L by positivity)
      linarith only [hlog_arg, h1]
    have hc := ceil_le_of_le (show 0 ≤ 96 * E * L by positivity) hdiv
    rw [symLMax_eq]; push_cast
    have hEL : 1 ≤ E * L := one_le_mul_of_one_le_of_one_le hE1 hL1
    linarith only [hc, hEL]
  -- 5. `symR`:
  have hlog_kl : Real.log (48 * (symK m ε : ℝ) * ((symLMax n m ε S + 1 : ℕ) : ℝ)) ≤
      35 * E * L := by
    have harg : 48 * (symK m ε : ℝ) * ((symLMax n m ε S + 1 : ℕ) : ℝ) ≤
        10 ^ 7 * E ^ 2 * L ^ 2 := by
      have hL' : ((symLMax n m ε S + 1 : ℕ) : ℝ) ≤ 100 * E * L := by push_cast; exact hLmax_le
      calc 48 * (symK m ε : ℝ) * ((symLMax n m ε S + 1 : ℕ) : ℝ)
          ≤ 48 * (260 * E * L) * (100 * E * L) := by gcongr
        _ = 1248000 * E ^ 2 * L ^ 2 := by ring
        _ ≤ 10 ^ 7 * E ^ 2 * L ^ 2 := by
            have hnn : 0 ≤ E ^ 2 * L ^ 2 := by positivity
            linarith only [hnn]
    have hKpos : (0 : ℝ) < (symK m ε : ℝ) := by exact_mod_cast (by omega : 0 < symK m ε)
    have h1 := Real.log_le_log (by positivity) harg
    have h1r : Real.log (10 ^ 7 * E ^ 2 * L ^ 2) =
        7 * Real.log 10 + 2 * Real.log E + 2 * Real.log L := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [h1r] at h1
    have h10 := log_ten_le_three
    have hlogE : Real.log E ≤ E := log_le_self_of_pos (by positivity)
    have hlogL : Real.log L ≤ L := log_le_self_of_pos (by positivity)
    have hEL : 1 ≤ E * L := one_le_mul_of_one_le_of_one_le hE1 hL1
    have hE_le : E ≤ E * L := le_mul_of_one_le_right (by positivity) hL1
    have hL_le : L ≤ E * L := le_mul_of_one_le_left (by positivity) hE1
    linarith only [h1, h10, hlogE, hlogL, hEL, hE_le, hL_le]
  have hε'sq : (48 / symEpsPrime ε) ^ 2 = 589824 * E ^ 2 := by
    rw [symEpsPrime_eq, div_div_eq_mul_div, div_eq_mul_inv, hinv_ε0]; ring
  have hKL_ge1 : (1 : ℝ) ≤ 48 * (symK m ε : ℝ) * ((symLMax n m ε S + 1 : ℕ) : ℝ) := by
    have h1 : (2 : ℝ) ≤ (symK m ε : ℝ) := by exact_mod_cast hK2
    have h2 : (1 : ℝ) ≤ ((symLMax n m ε S + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    nlinarith only [h1, h2]
  have hlog_kl_nn : 0 ≤ Real.log (48 * (symK m ε : ℝ) * ((symLMax n m ε S + 1 : ℕ) : ℝ)) :=
    Real.log_nonneg hKL_ge1
  have hR_le : (symR n m ε S : ℝ) ≤ 10 ^ 25 * S * E ^ 9 * L ^ 5 := by
    have hmain : 3 * (48 / symEpsPrime ε) ^ 2 / symTheta n m ε S *
        Real.log (48 * (symK m ε : ℝ) * ((symLMax n m ε S + 1 : ℕ) : ℝ)) ≤
        10 ^ 24 * S * E ^ 9 * L ^ 5 := by
      rw [hε'sq, div_eq_mul_inv]
      have hθS : (symTheta n m ε S)⁻¹ ≤ 10 ^ 16 * S * E ^ 6 * L ^ 4 :=
        hinv_θ.trans (by gcongr)
      calc 3 * (589824 * E ^ 2) * (symTheta n m ε S)⁻¹ *
            Real.log (48 * (symK m ε : ℝ) * ((symLMax n m ε S + 1 : ℕ) : ℝ))
          ≤ 3 * (589824 * E ^ 2) * (10 ^ 16 * S * E ^ 6 * L ^ 4) * (35 * E * L) := by
            gcongr
        _ = 61931520 * 10 ^ 16 * S * E ^ 9 * L ^ 5 := by ring
        _ ≤ 10 ^ 24 * S * E ^ 9 * L ^ 5 := by
            have hnn : 0 ≤ S * E ^ 9 * L ^ 5 := by positivity
            linarith only [hnn]
    have hc := ceil_le_of_le (by positivity) hmain
    rw [symR_eq]; push_cast at hc ⊢
    have hge1 : 1 ≤ S * E ^ 9 * L ^ 5 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hS (one_le_pow₀ hE1))
        (one_le_pow₀ hL1)
    linarith only [hc, hge1]
  -- Bound `symR` with `symSeff ≤ (m + n)^2` to keep `log (symR)` free of `S`!
  have hR_seff : (symR n m ε S : ℝ) ≤ 10 ^ 25 * ((m : ℝ) + (n : ℝ)) ^ 2 * E ^ 9 * L ^ 5 := by
    have hmain : 3 * (48 / symEpsPrime ε) ^ 2 / symTheta n m ε S *
        Real.log (48 * (symK m ε : ℝ) * ((symLMax n m ε S + 1 : ℕ) : ℝ)) ≤
        10 ^ 24 * ((m : ℝ) + (n : ℝ)) ^ 2 * E ^ 9 * L ^ 5 := by
      rw [hε'sq, div_eq_mul_inv]
      have hθmn : (symTheta n m ε S)⁻¹ ≤ 10 ^ 16 * ((m : ℝ) + (n : ℝ)) ^ 2 * E ^ 6 * L ^ 4 :=
        hinv_θ.trans (by gcongr)
      calc 3 * (589824 * E ^ 2) * (symTheta n m ε S)⁻¹ *
            Real.log (48 * (symK m ε : ℝ) * ((symLMax n m ε S + 1 : ℕ) : ℝ))
          ≤ 3 * (589824 * E ^ 2) * (10 ^ 16 * ((m : ℝ) + (n : ℝ)) ^ 2 * E ^ 6 * L ^ 4) *
              (35 * E * L) := by gcongr
        _ = 61931520 * 10 ^ 16 * ((m : ℝ) + (n : ℝ)) ^ 2 * E ^ 9 * L ^ 5 := by ring
        _ ≤ 10 ^ 24 * ((m : ℝ) + (n : ℝ)) ^ 2 * E ^ 9 * L ^ 5 := by
            have hnn : 0 ≤ ((m : ℝ) + (n : ℝ)) ^ 2 * E ^ 9 * L ^ 5 := by positivity
            linarith only [hnn]
    have hc := ceil_le_of_le (by positivity) hmain
    rw [symR_eq]; push_cast at hc ⊢
    have hge1 : 1 ≤ ((m : ℝ) + (n : ℝ)) ^ 2 * E ^ 9 * L ^ 5 := by
      have hmn1 : (1 : ℝ) ≤ (m : ℝ) + (n : ℝ) := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [this, hm_pos]
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hmn1) (one_le_pow₀ hE1))
        (one_le_pow₀ hL1)
    linarith only [hc, hge1]
  exact ⟨hK_le, hLmax_le, hR_le, hR_seff, hinv_ν⟩

private theorem symParams_poly_bounds {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {ε S : ℝ}
    (hε : 0 < ε) (hS : 1 ≤ S) :
    let E := max 1 (1 / ε)
    let L := Real.log ((m : ℝ) + (n : ℝ))
    (symK m ε : ℝ) ≤ 260 * E * L ∧
    (symLMax n m ε S + 1 : ℝ) ≤ 100 * E * L ∧
    (symR n m ε S : ℝ) ≤ 10 ^ 25 * S * E ^ 9 * L ^ 5 ∧
    (symRhh n m ε S : ℝ) ≤ 2500 * E * L ∧
    (symNu ε)⁻¹ ≤ 50000 * E ^ 2 ∧
    (symKams m : ℝ) ≤ 9000 * L ∧
    (symKT m : ℝ) ≤ 600 * L ∧
    (symKH m ε : ℝ) ≤ 10 ^ 18 * E ^ 4 * L ∧
    (symKcnt m ε : ℝ) ≤ 400002 * E ^ 2 * L := by
  set E : ℝ := max 1 (1 / ε)
  set L : ℝ := Real.log ((m : ℝ) + (n : ℝ))
  have hE1 : 1 ≤ E := le_max_left 1 _
  have hL1 : 1 ≤ L := one_le_log_mn hn hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmn_pos : (0 : ℝ) < (m : ℝ) + (n : ℝ) := by positivity
  obtain ⟨hν_pos, hν_le, _, _⟩ := symNu_bounds hε
  obtain ⟨hK_le, hLmax_le, hR_le, hR_seff, hinv_ν⟩ := symParams_poly_bounds_core hn hm hε hS
  -- 6. `symRhh`:
  have hRhh_le : (symRhh n m ε S : ℝ) ≤ 2500 * E * L := by
    have harg : 12 * ((symLMax n m ε S + 1 : ℕ) : ℝ) * (symR n m ε S : ℝ) * (m : ℝ) ^ 2 *
        (n + 2 : ℝ) ≤ 10 ^ 29 * ((m : ℝ) + (n : ℝ)) ^ 5 * E ^ 10 * L ^ 6 := by
      have hL' : ((symLMax n m ε S + 1 : ℕ) : ℝ) ≤ 100 * E * L := by push_cast; exact hLmax_le
      have hm2 : (m : ℝ) ^ 2 ≤ ((m : ℝ) + (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hm_pos.le (by linarith only [hn_pos]) 2
      have hn2 : (n + 2 : ℝ) ≤ 2 * ((m : ℝ) + (n : ℝ)) := by
        have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [h2, hm_pos]
      have h12 : 12 * ((symLMax n m ε S + 1 : ℕ) : ℝ) * (symR n m ε S : ℝ) ≤
          12 * (100 * E * L) * (10 ^ 25 * ((m : ℝ) + (n : ℝ)) ^ 2 * E ^ 9 * L ^ 5) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hL' (by norm_num)) hR_seff (Nat.cast_nonneg _)
          (by positivity)
      have h34 : (m : ℝ) ^ 2 * (n + 2 : ℝ) ≤ ((m : ℝ) + (n : ℝ)) ^ 2 * (2 * ((m : ℝ) + (n : ℝ))) :=
        mul_le_mul hm2 hn2 (by linarith only [hn_pos]) (sq_nonneg _)
      have hE_nn : 0 ≤ E := by linarith only [hE1]
      have hL_nn : 0 ≤ L := by linarith only [hL1]
      have h12_nn : 0 ≤ 12 * (100 * E * L) * (10 ^ 25 * ((m : ℝ) + (n : ℝ)) ^ 2 * E ^ 9 * L ^ 5) :=
        mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) hE_nn) hL_nn))
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg hE_nn 9))
            (pow_nonneg hL_nn 5))
      have hprod := mul_le_mul h12 h34 (mul_nonneg (sq_nonneg _) (by linarith only [hn_pos])) h12_nn
      have heq : 12 * (100 * E * L) * (10 ^ 25 * ((m : ℝ) + (n : ℝ)) ^ 2 * E ^ 9 * L ^ 5) *
          (((m : ℝ) + (n : ℝ)) ^ 2 * (2 * ((m : ℝ) + (n : ℝ)))) =
          2400 * 10 ^ 25 * ((m : ℝ) + (n : ℝ)) ^ 5 * E ^ 10 * L ^ 6 := by ring
      have hnn : 0 ≤ ((m : ℝ) + (n : ℝ)) ^ 5 * E ^ 10 * L ^ 6 :=
        mul_nonneg (mul_nonneg (pow_nonneg hmn_pos.le 5) (pow_nonneg (by linarith only [hE1]) 10))
          (pow_nonneg (by linarith only [hL1]) 6)
      linarith only [hprod, heq, hnn]
    have hRpos : (0 : ℝ) < (symR n m ε S : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hLpos : (0 : ℝ) < ((symLMax n m ε S + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have harg_pos : 0 < 12 * ((symLMax n m ε S + 1 : ℕ) : ℝ) * (symR n m ε S : ℝ) * (m : ℝ) ^ 2 *
        (n + 2 : ℝ) :=
      mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hLpos) hRpos) (sq_pos_of_pos hm_pos))
        (by linarith only [hn_pos])
    have h1 := Real.log_le_log harg_pos harg
    have h1r : Real.log (10 ^ 29 * ((m : ℝ) + (n : ℝ)) ^ 5 * E ^ 10 * L ^ 6) =
        29 * Real.log 10 + 5 * L + 10 * Real.log E + 6 * Real.log L := by
      have hEpos : 0 < E := by linarith only [hE1]
      have hLpos' : 0 < L := by linarith only [hL1]
      rw [Real.log_mul (mul_pos (mul_pos (by norm_num) (pow_pos hmn_pos 5)) (pow_pos hEpos 10)).ne'
          (pow_pos hLpos' 6).ne',
        Real.log_mul (mul_pos (by norm_num) (pow_pos hmn_pos 5)).ne' (pow_pos hEpos 10).ne',
        Real.log_mul (by norm_num) (pow_pos hmn_pos 5).ne',
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [h1r] at h1
    have h10 := log_ten_le_three
    have hlogE : Real.log E ≤ E := log_le_self_of_pos (by positivity)
    have hlogL : Real.log L ≤ L := log_le_self_of_pos (by positivity)
    have hEL : 1 ≤ E * L := one_le_mul_of_one_le_of_one_le hE1 hL1
    have hE_le : E ≤ E * L := le_mul_of_one_le_right (by positivity) hL1
    have hL_le : L ≤ E * L := le_mul_of_one_le_left (by positivity) hE1
    have hlog_ub : Real.log (12 * ((symLMax n m ε S + 1 : ℕ) : ℝ) * (symR n m ε S : ℝ) *
        (m : ℝ) ^ 2 * (n + 2 : ℝ)) ≤ 108 * E * L := by
      linarith only [h1, h10, hlogE, hlogL, hEL, hE_le, hL_le]
    have hlog98 : (1 / 16 : ℝ) ≤ Real.log (9 / 8) := by
      have h := log_one_add_ge_half (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)
      rw [show (1 : ℝ) + 1 / 8 = 9 / 8 by norm_num] at h
      linarith only [h]
    have hdiv : Real.log (12 * ((symLMax n m ε S + 1 : ℕ) : ℝ) * (symR n m ε S : ℝ) *
        (m : ℝ) ^ 2 * (n + 2 : ℝ)) / Real.log (9 / 8) ≤ 1728 * E * L := by
      rw [div_le_iff₀ (by linarith only [hlog98])]
      have hmul := mul_le_mul_of_nonneg_left hlog98 (show 0 ≤ 1728 * E * L by positivity)
      linarith only [hlog_ub, hmul]
    have hc := ceil_le_of_le (by positivity) hdiv
    rw [symRhh_eq]; push_cast at hc ⊢; linarith only [hc, hEL]
  -- 7. `symKams`, `symKT`, `symKH`, `symKcnt`:
  have hKams_le : (symKams m : ℝ) ≤ 9000 * L := by
    have hlogg : (1 / 2000 : ℝ) ≤ Real.log amsDecayGamma := by
      rw [amsDecayGamma_eq]
      have h := log_one_add_ge_half (by norm_num : (0 : ℝ) ≤ 1 / 1000) (by norm_num)
      rw [show (1 : ℝ) + 1 / 1000 = 1001 / 1000 by norm_num] at h
      linarith only [h]
    have hlogm2 : Real.log ((m : ℝ) ^ 2) ≤ 2 * L := by
      rw [Real.log_pow, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hm_pos (by linarith)) zero_le_two
    have hdiv : Real.log ((m : ℝ) ^ 2) / Real.log amsDecayGamma ≤ 4000 * L := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hlogg (show 0 ≤ 4000 * L by positivity)
      linarith
    have hc := ceil_le_of_le (by positivity) hdiv
    rw [symKams_eq, symKa_eq]; push_cast; linarith
  have hKT_le : (symKT m : ℝ) ≤ 600 * L := by
    have hlogg : (3 / 844 : ℝ) ≤ Real.log hhDecayGamma := by
      rw [hhDecayGamma_eq]
      have h := log_one_add_ge_half (by norm_num : (0 : ℝ) ≤ 3 / 422) (by norm_num)
      rw [show (1 : ℝ) + 3 / 422 = 425 / 422 by norm_num] at h
      linarith only [h]
    have hlogm : Real.log (m : ℝ) ≤ L := Real.log_le_log hm_pos (by linarith)
    have hdiv : Real.log (m : ℝ) / Real.log hhDecayGamma ≤ 282 * L := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hlogg (show 0 ≤ 282 * L by positivity)
      linarith
    have hc := ceil_le_of_le (by positivity) hdiv
    rw [symKT_eq, symKt_eq]; push_cast; linarith
  have hKH_le : (symKH m ε : ℝ) ≤ 10 ^ 18 * E ^ 4 * L := by
    have harg : (symKT m : ℝ) * (4096 / (symNu ε * (1 / 2 : ℝ)) ^ 2) ≤
        10 ^ 17 * E ^ 4 * L := by
      have hdiv : 4096 / (symNu ε * (1 / 2 : ℝ)) ^ 2 = 16384 * ((symNu ε)⁻¹) ^ 2 := by
        field_simp [hν_pos.ne']; ring
      rw [hdiv]
      have hsq : ((symNu ε)⁻¹) ^ 2 ≤ (50000 * E ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hinv_ν 2
      calc (symKT m : ℝ) * (16384 * ((symNu ε)⁻¹) ^ 2)
          ≤ (600 * L) * (16384 * (50000 * E ^ 2) ^ 2) := by gcongr
        _ = 24576000000000000 * E ^ 4 * L := by ring
        _ ≤ 10 ^ 17 * E ^ 4 * L := by
            have hnn : 0 ≤ E ^ 4 * L := by positivity
            linarith only [hnn]
    have hc := ceil_le_of_le (by positivity) harg
    rw [symKH_eq]; push_cast
    have hge1 : 1 ≤ E ^ 4 * L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE1) hL1
    linarith only [hc, hge1]
  have hKcnt_le : (symKcnt m ε : ℝ) ≤ 400002 * E ^ 2 * L := by
    have hlogν : symNu ε / 8 ≤ Real.log (1 + symNu ε / 4) := by
      have h := log_one_add_ge_half (show 0 ≤ symNu ε / 4 by positivity) (by linarith only [hν_le])
      linarith only [h]
    have hlogm : Real.log (m : ℝ) ≤ L := Real.log_le_log hm_pos (by linarith only [hn_pos])
    have hdiv : Real.log (m : ℝ) / Real.log (1 + symNu ε / 4) ≤ 400000 * E ^ 2 * L := by
      rw [div_le_iff₀ (by linarith only [hlogν, hν_pos])]
      have h1 : 1 ≤ symNu ε * (50000 * E ^ 2) := (inv_le_iff_one_le_mul₀' hν_pos).mp hinv_ν
      have h2 := mul_le_mul_of_nonneg_left hlogν (show 0 ≤ 400000 * E ^ 2 * L by positivity)
      have h3 : 400000 * E ^ 2 * L * (symNu ε / 8) = (symNu ε * (50000 * E ^ 2)) * L := by ring
      have h4 : L ≤ (symNu ε * (50000 * E ^ 2)) * L := le_mul_of_one_le_left (by positivity) h1
      linarith only [hlogm, h2, h3, h4]
    have hc := ceil_le_of_le (by positivity) hdiv
    rw [symKcnt_eq]; push_cast
    have hge1 : 1 ≤ E ^ 2 * L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE1) hL1
    linarith only [hc, hge1]
  exact ⟨hK_le, hLmax_le, hR_le, hRhh_le, hinv_ν, hKams_le, hKT_le, hKH_le, hKcnt_le⟩

/-- **Theorem `thm:sym:universal` (Space bound, `main.tex:282-285`)**:
There exists an absolute constant `C > 0` such that for all `n ≥ 2`, `m ≥ 1`, `ε > 0`, and `S ≥ 1`,
`universalSymNorm n W m ε S` uses at most `b` bits of working state memory on streams of length
`≤ m`, with `b ≤ C * S * (max 1 (1 / ε)) ^ 16 * (log (m + n)) ^ 9` (which is
`C * S * (1 / ε) ^ 16 * (log (m + n)) ^ 9` for `ε ∈ (0, 1]`). -/
theorem spaceLE_universalSymNorm :
    ∃ C : ℝ, 0 < C ∧ ∀ {n W m : ℕ} {ε S : ℝ},
      2 ≤ n → 1 ≤ m → 0 < ε → 1 ≤ S →
      ∃ b : ℕ,
        (universalSymNorm n W m ε S).SpaceLE m b ∧
        (b : ℝ) ≤ C * S * (max 1 (1 / ε)) ^ 16 * (Real.log ((m : ℝ) + (n : ℝ))) ^ 9 := by
  refine ⟨10 ^ 55, by positivity, ?_⟩
  intro n W m ε S hn hm hε hS
  set E : ℝ := max 1 (1 / ε)
  set L : ℝ := Real.log ((m : ℝ) + (n : ℝ))
  have hE1 : 1 ≤ E := le_max_left 1 _
  have hL1 : 1 ≤ L := one_le_log_mn hn hm
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using log_one_add_ge_half zero_le_one le_rfl
  obtain ⟨_, hLmax_le, hR_le, hRhh_le, hinv_ν, hKams_le, hKT_le, hKH_le, hKcnt_le⟩ :=
    symParams_poly_bounds hn hm hε hS
  obtain ⟨hν_pos, _, _, _⟩ := symNu_bounds hε
  set cap := hhStateCap n m (1 / 2) (symNu ε) (symRhh n m ε S) (symKams m) (symKT m)
    (symKH m ε) (symKcnt m ε)
  have hcap_pos : 1 ≤ cap := by
    dsimp only [cap]; rw [hhStateCap_eq]
    have h1 : 1 ≤ (m + 1) * (symKams m + 1) *
        ((m + 1) * (2 * m + 1) ^ (2 * symRhh n m ε S * amsInnerK)) ^ symKams m :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
        (pow_pos (Nat.mul_pos (Nat.succ_pos _) (pow_pos (by omega) _)) _)
    have h2 : 1 ≤ (symKT m + 1) *
        ((m + 1) * (2 * m + 1) ^
          (2 * symRhh n m ε S * (2 ^ csBucketBits (symNu ε * (1 / 2) / 32) + 100))) ^ symKT m :=
      Nat.mul_pos (Nat.succ_pos _)
        (pow_pos (Nat.mul_pos (Nat.succ_pos _) (pow_pos (by omega) _)) _)
    have h3 : 1 ≤ (symKH m ε + 1) *
        (max (n * (m + 1) * ((m + 1) * (2 * symKcnt m ε + 1) *
          ((m + 1) ^ 2) ^ (2 * symKcnt m ε))) 1) ^ symKH m ε :=
      Nat.mul_pos (Nat.succ_pos _) (pow_pos (le_max_right _ 1) _)
    exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
  -- Bound `Real.log (cap : ℝ) ≤ 10 ^ 27 * E ^ 6 * L ^ 3`.
  have hlog_m1 : Real.log ((m : ℝ) + 1) ≤ L :=
    Real.log_le_log (by positivity) (by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [hn2])
  have hlog_2m1 : Real.log (2 * (m : ℝ) + 1) ≤ 2 * L := by
    have hle : 2 * (m : ℝ) + 1 ≤ ((m : ℝ) + (n : ℝ)) ^ 2 := by
      have h1 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith only [h1, h2]
    have h := Real.log_le_log (by positivity) hle
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have h2M_le : ((2 ^ csBucketBits (symNu ε * (1 / 2) / 32) : ℕ) : ℝ) ≤ 10 ^ 16 * E ^ 4 := by
    rw [csBucketBits_eq]
    have h1 := pow_clog_two_le (Nat.ceil (192 / (symNu ε * (1 / 2) / 32) ^ 2) + 1) (Nat.succ_pos _)
    have h1r : ((2 ^ Nat.clog 2 (Nat.ceil (192 / (symNu ε * (1 / 2) / 32) ^ 2) + 1) : ℕ) : ℝ) ≤
        2 * ((Nat.ceil (192 / (symNu ε * (1 / 2) / 32) ^ 2) : ℝ) + 1) := by exact_mod_cast h1
    have harg : 192 / (symNu ε * (1 / 2) / 32) ^ 2 ≤ 2 * 10 ^ 15 * E ^ 4 := by
      have heq : 192 / (symNu ε * (1 / 2) / 32) ^ 2 = 786432 * ((symNu ε)⁻¹) ^ 2 := by
        field_simp [hν_pos.ne']; ring
      rw [heq]
      have hsq : ((symNu ε)⁻¹) ^ 2 ≤ (50000 * E ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hinv_ν 2
      calc 786432 * ((symNu ε)⁻¹) ^ 2 ≤ 786432 * (50000 * E ^ 2) ^ 2 := by gcongr
        _ = 1966080000000000 * E ^ 4 := by ring
        _ ≤ 2 * 10 ^ 15 * E ^ 4 := by
            have hnn : 0 ≤ E ^ 4 := by positivity
            linarith only [hnn]
    have hc := ceil_le_of_le (by positivity) harg
    have hE4 : 1 ≤ E ^ 4 := one_le_pow₀ hE1
    linarith only [h1r, hc, hE4]
  have hlog_cap : Real.log (cap : ℝ) ≤ 10 ^ 27 * E ^ 6 * L ^ 3 := by
    set F1 : ℕ := (m + 1) * (symKams m + 1) *
      ((m + 1) * (2 * m + 1) ^ (2 * symRhh n m ε S * amsInnerK)) ^ symKams m
    set F2 : ℕ := (symKT m + 1) * ((m + 1) * (2 * m + 1) ^
      (2 * symRhh n m ε S * (2 ^ csBucketBits (symNu ε * (1 / 2) / 32) + 100))) ^ symKT m
    set F3 : ℕ := (symKH m ε + 1) * (max (n * (m + 1) * ((m + 1) * (2 * symKcnt m ε + 1) *
      ((m + 1) ^ 2) ^ (2 * symKcnt m ε))) 1) ^ symKH m ε
    have hF1_pos : (0 : ℝ) < (F1 : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos _))
        (pow_pos (Nat.mul_pos (Nat.succ_pos m) (pow_pos (by omega) _)) _)
    have hF2_pos : (0 : ℝ) < (F2 : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.succ_pos _)
        (pow_pos (Nat.mul_pos (Nat.succ_pos m) (pow_pos (by omega) _)) _)
    have hF3_pos : (0 : ℝ) < (F3 : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.succ_pos _) (pow_pos (le_max_right _ 1) _)
    have hcap_eq : (cap : ℝ) = (F1 : ℝ) * (F2 : ℝ) * (F3 : ℝ) := by
      dsimp only [cap, F1, F2, F3]; rw [hhStateCap_eq]; push_cast; rfl
    rw [hcap_eq, Real.log_mul (mul_pos hF1_pos hF2_pos).ne' hF3_pos.ne',
      Real.log_mul hF1_pos.ne' hF2_pos.ne']
    have hE_pows : 1 ≤ E ^ 6 ∧ E ≤ E ^ 6 ∧ E ^ 5 ≤ E ^ 6 ∧ E ^ 4 ≤ E ^ 6 :=
      ⟨one_le_pow₀ hE1, by simpa using pow_le_pow_right₀ hE1 (show 1 ≤ 6 by omega),
        pow_le_pow_right₀ hE1 (by omega), pow_le_pow_right₀ hE1 (by omega)⟩
    have hL_pows : 1 ≤ L ^ 3 ∧ L ≤ L ^ 3 ∧ L ^ 2 ≤ L ^ 3 :=
      ⟨one_le_pow₀ hL1, by simpa using pow_le_pow_right₀ hL1 (show 1 ≤ 3 by omega),
        pow_le_pow_right₀ hL1 (by omega)⟩
    have h1_le6 : 1 ≤ E ^ 6 * L ^ 3 := one_le_mul_of_one_le_of_one_le hE_pows.1 hL_pows.1
    have hlog1_nn : 0 ≤ Real.log ((m : ℝ) + 1) :=
      Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) m])
    have hlog2_nn : 0 ≤ Real.log (2 * (m : ℝ) + 1) :=
      Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) m])
    -- Factor 1:
    have hlogF1 : Real.log (F1 : ℝ) ≤ 10 ^ 20 * E ^ 6 * L ^ 3 := by
      dsimp only [F1]; push_cast
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      have h1 : Real.log ((symKams m : ℝ) + 1) ≤ (symKams m : ℝ) + 1 :=
        log_le_self_of_pos (by positivity)
      have hamsK : (amsInnerK : ℝ) = 96000000 := by rw [amsInnerK_eq]; norm_num
      rw [hamsK]
      have hterm : (symKams m : ℝ) * (Real.log ((m : ℝ) + 1) +
          2 * (symRhh n m ε S : ℝ) * 96000000 * Real.log (2 * (m : ℝ) + 1)) ≤
          (9000 * L) * (L + 2 * (2500 * E * L) * 96000000 * (2 * L)) := by gcongr
      have hprod : (9000 * L) * (L + 2 * (2500 * E * L) * 96000000 * (2 * L)) ≤
          10 ^ 19 * E * L ^ 3 := by
        have h1' : L ^ 2 ≤ E * L ^ 3 :=
          hL_pows.2.2.trans (le_mul_of_one_le_left (by positivity) hE1)
        have h2' : (9000 * L) * (L + 2 * (2500 * E * L) * 96000000 * (2 * L)) =
            9000 * L ^ 2 + 8640000000000000 * E * L ^ 3 := by ring
        have hnn : 0 ≤ E * L ^ 3 := by positivity
        linarith only [h1', h2', hnn]
      have hE_le6 : E * L ^ 3 ≤ E ^ 6 * L ^ 3 :=
        mul_le_mul_of_nonneg_right hE_pows.2.1 (by positivity)
      have hL_le6 : L ≤ E ^ 6 * L ^ 3 :=
        le_trans hL_pows.2.1 (le_mul_of_one_le_left (by positivity) hE_pows.1)
      linarith only [hlog_m1, h1, hKams_le, hterm, hprod, hE_le6, hL_le6, h1_le6]
    -- Factor 2:
    have hlogF2 : Real.log (F2 : ℝ) ≤ 10 ^ 25 * E ^ 6 * L ^ 3 := by
      dsimp only [F2]; push_cast
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      have h1 : Real.log ((symKT m : ℝ) + 1) ≤ (symKT m : ℝ) + 1 :=
        log_le_self_of_pos (by positivity)
      have h2M' : (2 : ℝ) ^ csBucketBits (symNu ε * (1 / 2) / 32) + 100 ≤ 2 * 10 ^ 16 * E ^ 4 := by
        have hcast : (2 : ℝ) ^ csBucketBits (symNu ε * (1 / 2) / 32) =
            ((2 ^ csBucketBits (symNu ε * (1 / 2) / 32) : ℕ) : ℝ) := by norm_cast
        rw [hcast]
        have hE4 : 1 ≤ E ^ 4 := one_le_pow₀ hE1
        linarith only [h2M_le, hE4]
      have hterm : (symKT m : ℝ) * (Real.log ((m : ℝ) + 1) +
          2 * (symRhh n m ε S : ℝ) * ((2 : ℝ) ^ csBucketBits (symNu ε * (1 / 2) / 32) + 100) *
            Real.log (2 * (m : ℝ) + 1)) ≤
          (600 * L) * (L + 2 * (2500 * E * L) * (2 * 10 ^ 16 * E ^ 4) * (2 * L)) := by gcongr
      have hprod : (600 * L) * (L + 2 * (2500 * E * L) * (2 * 10 ^ 16 * E ^ 4) * (2 * L)) ≤
          10 ^ 24 * E ^ 5 * L ^ 3 := by
        have hE5 : 1 ≤ E ^ 5 := one_le_pow₀ hE1
        have h1' : L ^ 2 ≤ E ^ 5 * L ^ 3 :=
          hL_pows.2.2.trans (le_mul_of_one_le_left (by positivity) hE5)
        have h2' : (600 * L) * (L + 2 * (2500 * E * L) * (2 * 10 ^ 16 * E ^ 4) * (2 * L)) =
            600 * L ^ 2 + 12 * 10 ^ 22 * E ^ 5 * L ^ 3 := by ring
        have hnn : 0 ≤ E ^ 5 * L ^ 3 := by positivity
        linarith only [h1', h2', hnn]
      have hE5_le6 : E ^ 5 * L ^ 3 ≤ E ^ 6 * L ^ 3 :=
        mul_le_mul_of_nonneg_right hE_pows.2.2.1 (by positivity)
      have hL_le6 : L ≤ E ^ 6 * L ^ 3 :=
        le_trans hL_pows.2.1 (le_mul_of_one_le_left (by positivity) hE_pows.1)
      linarith only [h1, hKT_le, hterm, hprod, hE5_le6, hL_le6, h1_le6]
    -- Factor 3:
    have hlogF3 : Real.log (F3 : ℝ) ≤ 10 ^ 26 * E ^ 6 * L ^ 3 := by
      have hge1_nat : 1 ≤ n * (m + 1) * ((m + 1) * (2 * symKcnt m ε + 1) *
          ((m + 1) ^ 2) ^ (2 * symKcnt m ε)) :=
        Nat.mul_pos (Nat.mul_pos (by omega) (Nat.succ_pos _))
          (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
            (pow_pos (pow_pos (Nat.succ_pos _) 2) _))
      have hmax_eq : max (n * (m + 1) * ((m + 1) * (2 * symKcnt m ε + 1) *
          ((m + 1) ^ 2) ^ (2 * symKcnt m ε))) 1 =
          n * (m + 1) * ((m + 1) * (2 * symKcnt m ε + 1) *
            ((m + 1) ^ 2) ^ (2 * symKcnt m ε)) := max_eq_left hge1_nat
      dsimp only [F3]
      rw [hmax_eq]; push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
      push_cast
      have hlog_n : Real.log (n : ℝ) ≤ L :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < n))
          (by linarith only [Nat.cast_nonneg (α := ℝ) m])
      have h1 : Real.log ((symKH m ε : ℝ) + 1) ≤ (symKH m ε : ℝ) + 1 :=
        log_le_self_of_pos (by positivity)
      have h2 : Real.log (2 * (symKcnt m ε : ℝ) + 1) ≤ 2 * (symKcnt m ε : ℝ) + 1 :=
        log_le_self_of_pos (by positivity)
      have hinner : Real.log (n : ℝ) + Real.log ((m : ℝ) + 1) +
          (Real.log ((m : ℝ) + 1) + Real.log (2 * (symKcnt m ε : ℝ) + 1) +
            2 * (symKcnt m ε : ℝ) * (2 * Real.log ((m : ℝ) + 1))) ≤
          10 ^ 7 * E ^ 2 * L ^ 2 := by
        have hE2 : 1 ≤ E ^ 2 := one_le_pow₀ hE1
        have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
        have hEL : 1 ≤ E ^ 2 * L ^ 2 := one_le_mul_of_one_le_of_one_le hE2 hL2
        have h4 : 2 * (symKcnt m ε : ℝ) * (2 * Real.log ((m : ℝ) + 1)) ≤
            4 * (400002 * E ^ 2 * L) * L := by
          have hstep := mul_le_mul hKcnt_le hlog_m1 hlog1_nn (by positivity)
          linarith only [hstep]
        have hL_le_L2 : L ≤ L ^ 2 := by simpa using pow_le_pow_right₀ hL1 (show 1 ≤ 2 by omega)
        have hL_le2 : L ≤ E ^ 2 * L ^ 2 :=
          hL_le_L2.trans (le_mul_of_one_le_left (by positivity) hE2)
        have hE2L : E ^ 2 * L ≤ E ^ 2 * L ^ 2 :=
          mul_le_mul_of_nonneg_left hL_le_L2 (by positivity)
        have hmul_eq : 4 * (400002 * E ^ 2 * L) * L = 1600008 * E ^ 2 * L ^ 2 := by ring
        linarith only [hlog_n, hlog_m1, h2, hKcnt_le, h4, hmul_eq, hEL, hL_le2, hE2L]
      have houter : (symKH m ε : ℝ) * (Real.log (n : ℝ) + Real.log ((m : ℝ) + 1) +
          (Real.log ((m : ℝ) + 1) + Real.log (2 * (symKcnt m ε : ℝ) + 1) +
            2 * (symKcnt m ε : ℝ) * (2 * Real.log ((m : ℝ) + 1)))) ≤
          (10 ^ 18 * E ^ 4 * L) * (10 ^ 7 * E ^ 2 * L ^ 2) := by
        have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        have hlogc_nn : 0 ≤ Real.log (2 * (symKcnt m ε : ℝ) + 1) :=
          Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) (symKcnt m ε)])
        exact mul_le_mul hKH_le hinner (by positivity) (by positivity)
      have hKH_le6 : (symKH m ε : ℝ) ≤ 10 ^ 18 * E ^ 6 * L ^ 3 := by
        have h4 : E ^ 4 * L ≤ E ^ 6 * L ^ 3 := mul_le_mul hE_pows.2.2.2 hL_pows.2.1 (by positivity)
          (by positivity)
        linarith only [hKH_le, h4]
      have heq : (10 ^ 18 * E ^ 4 * L) * (10 ^ 7 * E ^ 2 * L ^ 2) = 10 ^ 25 * E ^ 6 * L ^ 3 := by
        ring
      linarith only [h1, hKH_le6, houter, heq, h1_le6]
    have hnn : 0 ≤ E ^ 6 * L ^ 3 := by positivity
    linarith only [hlogF1, hlogF2, hlogF3, hnn]
  -- Choose `b₁ = Nat.ceil (Real.log cap / Real.log 2) + 1` and `b = (L_max + 1) * R * b₁`.
  let b₁ : ℕ := Nat.ceil (Real.log (cap : ℝ) / Real.log 2) + 1
  let b : ℕ := (symLMax n m ε S + 1) * symR n m ε S * b₁
  refine ⟨b, spaceLE_universalSymNorm_cap hm hε ?_, ?_⟩
  · have hcap_le_2b1 : cap ≤ 2 ^ b₁ := by
      have hgt : (cap : ℝ) < (2 : ℝ) ^ b₁ :=
        nat_pow_gt_of_ceil_log one_lt_two (by exact_mod_cast hcap_pos)
      exact_mod_cast hgt.le
    calc cap ^ ((symLMax n m ε S + 1) * symR n m ε S)
        ≤ (2 ^ b₁) ^ ((symLMax n m ε S + 1) * symR n m ε S) := Nat.pow_le_pow_left hcap_le_2b1 _
      _ = 2 ^ b := by rw [← pow_mul, mul_comm]
  · have hb1_le : (b₁ : ℝ) ≤ 3 * 10 ^ 27 * E ^ 6 * L ^ 3 := by
      have hdiv : Real.log (cap : ℝ) / Real.log 2 ≤ 2 * 10 ^ 27 * E ^ 6 * L ^ 3 := by
        rw [div_le_iff₀ (by linarith only [hlog2])]
        have hmul :=
          mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ 2 * 10 ^ 27 * E ^ 6 * L ^ 3 by positivity)
        linarith only [hlog_cap, hmul]
      have hc := ceil_le_of_le (by positivity) hdiv
      dsimp only [b₁]; push_cast
      have h1 : 1 ≤ E ^ 6 * L ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE1) (one_le_pow₀ hL1)
      linarith only [hc, h1]
    dsimp only [b]; push_cast
    calc ((symLMax n m ε S : ℝ) + 1) * (symR n m ε S : ℝ) * (b₁ : ℝ)
        ≤ (100 * E * L) * (10 ^ 25 * S * E ^ 9 * L ^ 5) * (3 * 10 ^ 27 * E ^ 6 * L ^ 3) := by
          gcongr
      _ = 3 * 10 ^ 54 * S * E ^ 16 * L ^ 9 := by ring
      _ ≤ 10 ^ 55 * S * E ^ 16 * L ^ 9 := by
          have hnn : 0 ≤ S * E ^ 16 * L ^ 9 := by positivity
          linarith only [hnn]

/-- **Theorem `thm:sym:norm` (Space bound, `main.tex:255-258`)**:
There exists an absolute constant `C > 0` such that for all `n ≥ 2`, `m ≥ 1`, `ε > 0`, and any
symmetric norm `ℓ : SymmetricNorm n`, `symNorm W m ε ℓ` uses at most `b` bits of working memory on
streams of length `≤ m`, with `b ≤ C * (mmc ℓ) ^ 2 * (max 1 (1 / ε)) ^ 16 * (log (m + n)) ^ 9`. -/
theorem spaceLE_symNorm :
    ∃ C : ℝ, 0 < C ∧ ∀ {n W m : ℕ} {ε : ℝ},
      2 ≤ n → 1 ≤ m → 0 < ε → ∀ (ℓ : SymmetricNorm n),
      ∃ b : ℕ,
        (symNorm W m ε ℓ).SpaceLE m b ∧
        (b : ℝ) ≤ C * (mmc ℓ) ^ 2 * (max 1 (1 / ε)) ^ 16 * (Real.log ((m : ℝ) + (n : ℝ))) ^ 9 := by
  obtain ⟨C, hC, hU⟩ := spaceLE_universalSymNorm
  refine ⟨C, hC, fun {n W m ε} hn hm hε ℓ ↦ ?_⟩
  have hS : 1 ≤ (mmc ℓ) ^ 2 := by nlinarith [one_le_mmc ℓ]
  obtain ⟨b, hsp, hb⟩ := hU (W := W) hn hm hε hS
  refine ⟨b, ?_, hb⟩
  intro A hA
  rw [symNorm_eq, PMF.support_map] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  have hB_sp := hsp B hB
  -- Re-indexing only the output function preserves the set of reachable states.
  have hreach : ({ init := B.init, update := B.update, output := fun q ↦ B.output q ℓ } :
      Algorithm _ _ ℝ).reachable m = B.reachable m := by
    ext q
    simp only [Algorithm.reachable, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨s, hs, rfl⟩ <;> refine ⟨s, hs, ?_⟩
    · clear hs; induction s using List.reverseRecOn with
      | nil => rfl
      | append_singleton s a ih =>
        rw [Algorithm.state_append, Algorithm.state_append, ih]; rfl
    · clear hs; induction s using List.reverseRecOn with
      | nil => rfl
      | append_singleton s a ih =>
        rw [Algorithm.state_append, Algorithm.state_append, ih]; rfl
  obtain ⟨enc, henc⟩ := hB_sp
  exact ⟨enc, hreach ▸ henc⟩

end Papers.arxiv_2109_01635
