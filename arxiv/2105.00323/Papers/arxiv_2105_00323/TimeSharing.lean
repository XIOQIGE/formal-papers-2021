module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Vahid, Shih-Chun Lin, I-Hsiang
   Wang, Yi-Chun Lai, "Content Delivery over Broadcast Erasure Channels with Distributed Random
   Cache", arXiv:2105.00323 (v1), https://arxiv.org/abs/2105.00323, DOI:
   https://doi.org/10.1109/JSAIT.2021.3126622. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Topology
public import Papers.arxiv_2105_00323.BlockConcatenation

/-!
# Operational Time-Sharing Convexity of Capacity Regions

This module proves operational time-sharing convexity (`Convex ℝ`) for all 10 CSIT /
cache-knowledge operational capacity regions of `arXiv:2105.00323v1` by instantiating
`BlockConcatenation` at `k₁ = n / 2` and `k₂ = n - n / 2` to obtain midpoint closure of achievable
rate pairs, and deducing `Convex ℝ (closure S)` via dyadic approximation.

## Source correspondence

In `main.tex`:
- `\label{Section:Problem_BIC}` (lines 302–310) and `\label{Section:Achievability_NonBlind}`
  (lines 689–693): operational time-sharing convexity of capacity regions.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_00323

private lemma convex_closure_of_midpoint {S : Set (ℝ × ℝ)}
    (hmid : ∀ P ∈ S, ∀ Q ∈ S, ((1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q) ∈ S) :
    Convex ℝ (closure S) := by
  have hcont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (1 / 2 : ℝ) • p.1 + (1 / 2 : ℝ) • p.2) :=
    (continuous_fst.const_smul (1 / 2 : ℝ)).add (continuous_snd.const_smul (1 / 2 : ℝ))
  have hmid_cl : ∀ P ∈ closure S, ∀ Q ∈ closure S,
      ((1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q) ∈ closure S := fun P hP Q hQ ↦
    map_mem_closure₂ (f := fun x y : ℝ × ℝ ↦ (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) hcont hP hQ hmid
  intro P hP Q hQ a b ha hb hab
  let φ : ℝ → ℝ × ℝ := fun t ↦ (1 - t) • P + t • Q
  have hdyadic : ∀ (k j : ℕ), j ≤ 2 ^ k → φ ((j : ℝ) / (2 ^ k : ℝ)) ∈ closure S := by
    intro k
    induction k with
    | zero =>
      intro j hj
      interval_cases j
      · simpa [φ] using hP
      · simpa [φ] using hQ
    | succ k ih =>
      intro j hj
      rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
      · have hi : i ≤ 2 ^ k := by rw [pow_succ'] at hj; omega
        have hfrac : ((2 * i : ℕ) : ℝ) / (2 ^ (k + 1) : ℝ) = (i : ℝ) / (2 ^ k : ℝ) := by
          push_cast [pow_succ']; field_simp
        rw [hfrac]
        exact ih i hi
      · have hi1 : i + 1 ≤ 2 ^ k := by rw [pow_succ'] at hj; omega
        have hpt : φ (((2 * i + 1 : ℕ) : ℝ) / (2 ^ (k + 1) : ℝ)) =
            (1 / 2 : ℝ) • φ ((i : ℝ) / (2 ^ k : ℝ)) +
              (1 / 2 : ℝ) • φ (((i + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)) := by
          ext <;> dsimp [φ] <;> push_cast [pow_succ'] <;> field_simp <;> ring
        rw [hpt]
        exact hmid_cl _ (ih i (by omega)) _ (ih (i + 1) hi1)
  have hb1 : b ≤ 1 := by linarith
  let tSeq : ℕ → ℝ := fun k ↦ ((Nat.floor (b * (2 ^ k : ℝ)) : ℕ) : ℝ) / (2 ^ k : ℝ)
  have ht_mem : ∀ k : ℕ, φ (tSeq k) ∈ closure S := by
    intro k
    refine hdyadic k (Nat.floor (b * (2 ^ k : ℝ))) (Nat.floor_le_of_le ?_)
    push_cast
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
  have ht_lim : Filter.Tendsto tSeq Filter.atTop (nhds b) := by
    have hlow : Filter.Tendsto (fun k : ℕ ↦ b - (1 / 2 : ℝ) ^ k) Filter.atTop (nhds b) := by
      simpa using (tendsto_const_nhds (x := b)).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
      (Filter.Eventually.of_forall fun k ↦ ?_) (Filter.Eventually.of_forall fun k ↦ ?_)
    · have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hfl : b * (2 ^ k : ℝ) - 1 ≤ ((Nat.floor (b * (2 ^ k : ℝ)) : ℕ) : ℝ) :=
        (Nat.sub_one_lt_floor _).le
      calc
        b - (1 / 2 : ℝ) ^ k = (b * (2 ^ k : ℝ) - 1) / (2 ^ k : ℝ) := by
          rw [one_div, inv_pow]; field_simp [h2pos.ne']
        _ ≤ tSeq k := div_le_div_of_nonneg_right hfl h2pos.le
    · have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      exact (div_le_iff₀ h2pos).mpr (Nat.floor_le (mul_nonneg hb h2pos.le))
  have hφ_cont : Continuous φ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hφb : φ b ∈ closure S :=
    isClosed_closure.mem_of_tendsto (hφ_cont.continuousAt.tendsto.comp ht_lim)
      (Filter.Eventually.of_forall ht_mem)
  have heq : a • P + b • Q = φ b := by
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]
  rwa [heq]

private lemma tendsto_half_div_sum {mA mB : ℕ → ℕ} {rA rB : ℝ}
    (hA : Filter.Tendsto (fun k : ℕ ↦ (mA k : ℝ) / (k : ℝ)) Filter.atTop (nhds rA))
    (hB : Filter.Tendsto (fun k : ℕ ↦ (mB k : ℝ) / (k : ℝ)) Filter.atTop (nhds rB)) :
    Filter.Tendsto (fun n : ℕ ↦ ((mA (n / 2) + mB (n - n / 2) : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds ((1 / 2 : ℝ) * rA + (1 / 2 : ℝ) * rB)) := by
  have hdiv_atTop : Filter.Tendsto (fun n : ℕ ↦ n / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨2 * B, fun n hn ↦ by omega⟩
  have hsub_atTop : Filter.Tendsto (fun n : ℕ ↦ n - n / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨2 * B, fun n hn ↦ by omega⟩
  have hhalf1 : Filter.Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
    have hlow : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) / (n : ℝ))
        Filter.atTop (nhds (1 / 2 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (tendsto_const_div_nat_atTop (1 / 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have h2 : (n : ℝ) - 1 ≤ 2 * ((n / 2 : ℕ) : ℝ) := by
        have : n - 1 ≤ 2 * (n / 2) := by omega
        have hcast : ((n - 1 : ℕ) : ℝ) ≤ ((2 * (n / 2) : ℕ) : ℝ) := by exact_mod_cast this
        rw [Nat.cast_sub hn, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hcast
        exact hcast
      rw [show (1 / 2 : ℝ) - (1 / 2 : ℝ) / (n : ℝ) = ((n : ℝ) - 1) / (2 * (n : ℝ)) by
        field_simp [hn_pos.ne']]
      rw [div_le_div_iff₀ (by positivity) hn_pos]
      nlinarith
    · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have h2 : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
        have : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
        exact_mod_cast this
      rw [div_le_iff₀ hn_pos]
      linarith
  have hhalf2 : Filter.Tendsto (fun n : ℕ ↦ ((n - n / 2 : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
    have hlim : Filter.Tendsto (fun n : ℕ ↦ 1 - ((n / 2 : ℕ) : ℝ) / (n : ℝ))
        Filter.atTop (nhds (1 / 2 : ℝ)) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hhalf1
      norm_num at h
      exact h
    refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsum : ((n / 2 : ℕ) : ℝ) + ((n - n / 2 : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le (Nat.div_le_self n 2)
    field_simp [hn_pos.ne']
    linarith
  have hterm1 : Filter.Tendsto (fun n : ℕ ↦ (mA (n / 2) : ℝ) / (n : ℝ))
      Filter.atTop (nhds ((1 / 2 : ℝ) * rA)) := by
    have hmul := hhalf1.mul (hA.comp hdiv_atTop)
    refine hmul.congr' (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    have hk_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by
      have : 0 < n / 2 := by omega
      exact_mod_cast this
    dsimp only [Function.comp_apply]
    field_simp [hk_pos.ne']
  have hterm2 : Filter.Tendsto (fun n : ℕ ↦ (mB (n - n / 2) : ℝ) / (n : ℝ))
      Filter.atTop (nhds ((1 / 2 : ℝ) * rB)) := by
    have hmul := hhalf2.mul (hB.comp hsub_atTop)
    refine hmul.congr' (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    have hk_pos : (0 : ℝ) < ((n - n / 2 : ℕ) : ℝ) := by
      have : 0 < n - n / 2 := by omega
      exact_mod_cast this
    dsimp only [Function.comp_apply]
    field_simp [hk_pos.ne']
  refine (hterm1.add hterm2).congr' (Filter.Eventually.of_forall fun n ↦ ?_)
  push_cast
  ring

private lemma convex_closure_achievable
    {E D : ℕ → ℕ → ℕ → Type}
    (toEnc : ∀ {n m₁ m₂}, E n m₁ m₂ → DelayedCSITNonBlindEncoder n m₁ m₂)
    (toDec : ∀ {n m₁ m₂}, D n m₁ m₂ → DelayedCSITBlockDecoder n m₁ m₂)
    (concatE : ∀ {n k₁ k₂ m₁A m₁B m₂A m₂B} (_hk : k₁ + k₂ = n),
      E k₁ m₁A m₂A → E k₂ m₁B m₂B → E n (m₁A + m₁B) (m₂A + m₂B))
    (concatD : ∀ {n k₁ k₂ m₁A m₁B m₂A m₂B} (_hk : k₁ + k₂ = n),
      D k₁ m₁A m₂A → D k₂ m₁B m₂B → D n (m₁A + m₁B) (m₂A + m₂B))
    (htx : ∀ {n k₁ k₂ m₁A m₁B m₂A m₂B} (hk : k₁ + k₂ = n)
      (eA : E k₁ m₁A m₂A) (eB : E k₂ m₁B m₂B) w₁ w₂ g,
      (toEnc (concatE hk eA eB)).transmittedWord w₁ w₂ g =
        (concatDelayedEnc hk (toEnc eA) (toEnc eB)).transmittedWord w₁ w₂ g)
    (hdec1 : ∀ {n k₁ k₂ m₁A m₁B m₂A m₂B} (hk : k₁ + k₂ = n)
      (dA : D k₁ m₁A m₂A) (dB : D k₂ m₁B m₂B) x w₂ g,
      (toDec (concatD hk dA dB)).estimateW1 x w₂ g =
        (concatDelayedDec hk (toDec dA) (toDec dB)).estimateW1 x w₂ g)
    (hdec2 : ∀ {n k₁ k₂ m₁A m₁B m₂A m₂B} (hk : k₁ + k₂ = n)
      (dA : D k₁ m₁A m₂A) (dB : D k₂ m₁B m₂B) x w₁ g,
      (toDec (concatD hk dA dB)).estimateW2 x w₁ g =
        (concatDelayedDec hk (toDec dA) (toDec dB)).estimateW2 x w₁ g)
    (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    Convex ℝ (closure {R : ℝ × ℝ |
      ∃ (m₁ m₂ : ℕ → ℕ) (enc : ∀ n, E n (m₁ n) (m₂ n)) (dec : ∀ n, D n (m₁ n) (m₂ n)),
        Filter.Tendsto (fun n : ℕ ↦ (m₁ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.1) ∧
        Filter.Tendsto (fun n : ℕ ↦ (m₂ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.2) ∧
        Filter.Tendsto (fun n : ℕ ↦
          rx1AvgErrorProb (toEnc (enc n)) (toDec (dec n))
            δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun n : ℕ ↦
          rx2AvgErrorProb (toEnc (enc n)) (toDec (dec n))
            δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0)}) := by
  refine convex_closure_of_midpoint fun P ⟨m₁A, m₂A, encA, decA, hR₁A, hR₂A, herr₁A, herr₂A⟩
    Q ⟨m₁B, m₂B, encB, decB, hR₁B, hR₂B, herr₁B, herr₂B⟩ ↦ ?_
  have hk (n : ℕ) : n / 2 + (n - n / 2) = n := Nat.add_sub_of_le (Nat.div_le_self n 2)
  have hdiv_atTop : Filter.Tendsto (fun n : ℕ ↦ n / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨2 * B, fun n hn ↦ by omega⟩
  have hsub_atTop : Filter.Tendsto (fun n : ℕ ↦ n - n / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨2 * B, fun n hn ↦ by omega⟩
  refine ⟨fun n ↦ m₁A (n / 2) + m₁B (n - n / 2),
    fun n ↦ m₂A (n / 2) + m₂B (n - n / 2),
    fun n ↦ concatE (hk n) (encA (n / 2)) (encB (n - n / 2)),
    fun n ↦ concatD (hk n) (decA (n / 2)) (decB (n - n / 2)),
    tendsto_half_div_sum hR₁A hR₁B, tendsto_half_div_sum hR₂A hR₂B, ?_, ?_⟩
  · refine squeeze_zero
      (fun n ↦ rx1AvgErrorProb_nonneg _ _ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1)
      (fun n ↦ ?_) (by simpa using (herr₁A.comp hdiv_atTop).add (herr₁B.comp hsub_atTop))
    have hcongr : rx1AvgErrorProb
        (toEnc (concatE (hk n) (encA (n / 2)) (encB (n - n / 2))))
        (toDec (concatD (hk n) (decA (n / 2)) (decB (n - n / 2))))
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 =
      rx1AvgErrorProb
        (concatDelayedEnc (hk n) (toEnc (encA (n / 2))) (toEnc (encB (n - n / 2))))
        (concatDelayedDec (hk n) (toDec (decA (n / 2))) (toDec (decB (n - n / 2))))
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 :=
      rx1AvgErrorProb_congr δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 fun w₁ w₂ g ↦ by
        simp only [htx, hdec1]
    rw [hcongr]
    exact rx1AvgErrorProb_concat_le (hk n) _ _ _ _
      δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  · refine squeeze_zero
      (fun n ↦ rx2AvgErrorProb_nonneg _ _ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1)
      (fun n ↦ ?_) (by simpa using (herr₂A.comp hdiv_atTop).add (herr₂B.comp hsub_atTop))
    have hcongr : rx2AvgErrorProb
        (toEnc (concatE (hk n) (encA (n / 2)) (encB (n - n / 2))))
        (toDec (concatD (hk n) (decA (n / 2)) (decB (n - n / 2))))
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 =
      rx2AvgErrorProb
        (concatDelayedEnc (hk n) (toEnc (encA (n / 2))) (toEnc (encB (n - n / 2))))
        (concatDelayedDec (hk n) (toDec (decA (n / 2))) (toDec (decB (n - n / 2))))
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 :=
      rx2AvgErrorProb_congr δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 fun w₁ w₂ g ↦ by
        simp only [htx, hdec2]
    rw [hcongr]
    exact rx2AvgErrorProb_concat_le (hk n) _ _ _ _
      δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1

private lemma convex_closure_achievable_noCSIT {E : ℕ → ℕ → ℕ → Type}
    (toEnc : ∀ {n m₁ m₂}, E n m₁ m₂ → DelayedCSITNonBlindEncoder n m₁ m₂)
    (concatE : ∀ {n k₁ k₂ m₁A m₁B m₂A m₂B} (_hk : k₁ + k₂ = n),
      E k₁ m₁A m₂A → E k₂ m₁B m₂B → E n (m₁A + m₁B) (m₂A + m₂B))
    (htx : ∀ {n k₁ k₂ m₁A m₁B m₂A m₂B} (hk : k₁ + k₂ = n)
      (eA : E k₁ m₁A m₂A) (eB : E k₂ m₁B m₂B) w₁ w₂ g,
      (toEnc (concatE hk eA eB)).transmittedWord w₁ w₂ g =
        (concatDelayedEnc hk (toEnc eA) (toEnc eB)).transmittedWord w₁ w₂ g)
    (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    Convex ℝ (closure {R : ℝ × ℝ |
      ∃ (m₁ m₂ : ℕ → ℕ) (enc : ∀ n, E n (m₁ n) (m₂ n))
        (dec : ∀ n, NoCSITBlockDecoder n (m₁ n) (m₂ n)),
        Filter.Tendsto (fun n : ℕ ↦ (m₁ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.1) ∧
        Filter.Tendsto (fun n : ℕ ↦ (m₂ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.2) ∧
        Filter.Tendsto (fun n : ℕ ↦
          rx1AvgErrorProb (toEnc (enc n)) (dec n).toDelayedCSITBlockDecoder
            δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun n : ℕ ↦
          rx2AvgErrorProb (toEnc (enc n)) (dec n).toDelayedCSITBlockDecoder
            δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0)}) :=
  convex_closure_achievable toEnc NoCSITBlockDecoder.toDelayedCSITBlockDecoder concatE
    (fun hk ↦ concatNoCSITDec hk) htx (fun hk ↦ concatNoCSITDec_estimateW1 hk)
    (fun hk ↦ concatNoCSITDec_estimateW2 hk) δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1

private lemma convex_closure_achievable_oneSided {E : ℕ → ℕ → ℕ → Type}
    (toEnc : ∀ {n m₁ m₂}, E n m₁ m₂ → DelayedCSITNonBlindEncoder n m₁ m₂)
    (concatE : ∀ {n k₁ k₂ m₁A m₁B m₂A m₂B} (_hk : k₁ + k₂ = n),
      E k₁ m₁A m₂A → E k₂ m₁B m₂B → E n (m₁A + m₁B) (m₂A + m₂B))
    (htx : ∀ {n k₁ k₂ m₁A m₁B m₂A m₂B} (hk : k₁ + k₂ = n)
      (eA : E k₁ m₁A m₂A) (eB : E k₂ m₁B m₂B) w₁ w₂ g,
      (toEnc (concatE hk eA eB)).transmittedWord w₁ w₂ g =
        (concatDelayedEnc hk (toEnc eA) (toEnc eB)).transmittedWord w₁ w₂ g)
    (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    Convex ℝ (closure {R : ℝ × ℝ |
      ∃ (m₁ m₂ : ℕ → ℕ) (enc : ∀ n, E n (m₁ n) (m₂ n))
        (dec : ∀ n, OneSidedDelayedCSITBlockDecoder n (m₁ n) (m₂ n)),
        Filter.Tendsto (fun n : ℕ ↦ (m₁ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.1) ∧
        Filter.Tendsto (fun n : ℕ ↦ (m₂ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.2) ∧
        Filter.Tendsto (fun n : ℕ ↦
          rx1AvgErrorProb (toEnc (enc n)) (dec n).toDelayedCSITBlockDecoder
            δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun n : ℕ ↦
          rx2AvgErrorProb (toEnc (enc n)) (dec n).toDelayedCSITBlockDecoder
            δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0)}) :=
  convex_closure_achievable toEnc OneSidedDelayedCSITBlockDecoder.toDelayedCSITBlockDecoder
    concatE (fun hk ↦ concatOneSidedDec hk) htx (fun hk ↦ concatOneSidedDec_estimateW1 hk)
    (fun hk ↦ concatOneSidedDec_estimateW2 hk) δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1

private lemma convex_closure_achievable_delayed {E : ℕ → ℕ → ℕ → Type}
    (toEnc : ∀ {n m₁ m₂}, E n m₁ m₂ → DelayedCSITNonBlindEncoder n m₁ m₂)
    (concatE : ∀ {n k₁ k₂ m₁A m₁B m₂A m₂B} (_hk : k₁ + k₂ = n),
      E k₁ m₁A m₂A → E k₂ m₁B m₂B → E n (m₁A + m₁B) (m₂A + m₂B))
    (htx : ∀ {n k₁ k₂ m₁A m₁B m₂A m₂B} (hk : k₁ + k₂ = n)
      (eA : E k₁ m₁A m₂A) (eB : E k₂ m₁B m₂B) w₁ w₂ g,
      (toEnc (concatE hk eA eB)).transmittedWord w₁ w₂ g =
        (concatDelayedEnc hk (toEnc eA) (toEnc eB)).transmittedWord w₁ w₂ g)
    (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    Convex ℝ (closure {R : ℝ × ℝ |
      ∃ (m₁ m₂ : ℕ → ℕ) (enc : ∀ n, E n (m₁ n) (m₂ n))
        (dec : ∀ n, DelayedCSITBlockDecoder n (m₁ n) (m₂ n)),
        Filter.Tendsto (fun n : ℕ ↦ (m₁ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.1) ∧
        Filter.Tendsto (fun n : ℕ ↦ (m₂ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.2) ∧
        Filter.Tendsto (fun n : ℕ ↦
          rx1AvgErrorProb (toEnc (enc n)) (dec n)
            δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun n : ℕ ↦
          rx2AvgErrorProb (toEnc (enc n)) (dec n)
            δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0)}) :=
  convex_closure_achievable toEnc (fun d ↦ d) concatE (fun hk ↦ concatDelayedDec hk) htx
    (fun _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ rfl)
    δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1

/-- Operational time-sharing convexity of `operationalCapacityNoCSITBlind`. -/
theorem convex_operationalCapacityNoCSITBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    Convex ℝ
      (operationalCapacityNoCSITBlind δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) := by
  rw [operationalCapacityNoCSITBlind_def]
  refine convex_closure_achievable_noCSIT
    (fun (e : NoCSITBlindEncoder _ _ _) ↦ e.toDelayedCSITNonBlindEncoder)
    (fun {n k₁ k₂ _ _ _ _} _hk eA eB ↦
      ⟨fun t w₁ w₂ ↦ if ht : t.1 < k₁ then eA.encode ⟨t.1, ht⟩ (blockSliceL w₁) (blockSliceL w₂)
        else eB.encode ⟨t.1 - k₁, by omega⟩ (blockSliceR w₁) (blockSliceR w₂)⟩)
    ?_ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  intro _ k₁ _ _ _ _ _ hk eA eB w₁ w₂ g
  ext t; rw [concatDelayedEnc_transmittedWord_apply]
  repeat rw [NoCSITBlindEncoder.transmittedWord_toDelayedCSITNonBlindEncoder]
  by_cases ht : t.1 < k₁ <;> simp [ht]

/-- Operational time-sharing convexity of `operationalCapacityNoCSITSemiBlindRx2`. -/
theorem convex_operationalCapacityNoCSITSemiBlindRx2 (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    Convex ℝ (operationalCapacityNoCSITSemiBlindRx2 δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) := by
  rw [operationalCapacityNoCSITSemiBlindRx2_def]
  refine convex_closure_achievable_noCSIT
    (fun (e : NoCSITSemiBlindRx2Encoder _ _ _) ↦
      e.toNoCSITNonBlindEncoder.toDelayedCSITNonBlindEncoder)
    (fun {n k₁ k₂ _ _ _ _} _hk eA eB ↦
      ⟨fun t w₁c w₁u w₂ e₂ ↦ if ht : t.1 < k₁ then
        eA.encode ⟨t.1, ht⟩ (blockSliceL w₁c) (blockSliceL w₁u)
          (blockSliceL w₂) (blockSliceL e₂)
      else eB.encode ⟨t.1 - k₁, by omega⟩
        (blockSliceR w₁c) (blockSliceR w₁u) (blockSliceR w₂) (blockSliceR e₂)⟩)
    ?_ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  intro _ k₁ _ _ _ _ _ hk eA eB w₁ w₂ g
  ext t; rw [concatDelayedEnc_transmittedWord_apply]
  repeat rw [NoCSITNonBlindEncoder.transmittedWord_toDelayedCSITNonBlindEncoder]
  repeat rw [NoCSITSemiBlindRx2Encoder.transmittedWord_toNoCSITNonBlindEncoder]
  by_cases ht : t.1 < k₁ <;> simp [ht]

/-- Operational time-sharing convexity of `operationalCapacityNoCSITSemiBlindRx1`. -/
theorem convex_operationalCapacityNoCSITSemiBlindRx1 (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    Convex ℝ (operationalCapacityNoCSITSemiBlindRx1 δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) := by
  rw [operationalCapacityNoCSITSemiBlindRx1_def]
  refine convex_closure_achievable_noCSIT
    (fun (e : NoCSITSemiBlindRx1Encoder _ _ _) ↦
      e.toNoCSITNonBlindEncoder.toDelayedCSITNonBlindEncoder)
    (fun {n k₁ k₂ _ _ _ _} _hk eA eB ↦
      ⟨fun t w₁ w₂c w₂u e₁ ↦ if ht : t.1 < k₁ then
        eA.encode ⟨t.1, ht⟩ (blockSliceL w₁) (blockSliceL w₂c)
          (blockSliceL w₂u) (blockSliceL e₁)
      else eB.encode ⟨t.1 - k₁, by omega⟩
        (blockSliceR w₁) (blockSliceR w₂c) (blockSliceR w₂u) (blockSliceR e₁)⟩)
    ?_ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  intro _ k₁ _ _ _ _ _ hk eA eB w₁ w₂ g
  ext t; rw [concatDelayedEnc_transmittedWord_apply]
  repeat rw [NoCSITNonBlindEncoder.transmittedWord_toDelayedCSITNonBlindEncoder]
  repeat rw [NoCSITSemiBlindRx1Encoder.transmittedWord_toNoCSITNonBlindEncoder]
  by_cases ht : t.1 < k₁ <;> simp [ht]

/-- Operational time-sharing convexity of `operationalCapacityNoCSITNonBlind`. -/
theorem convex_operationalCapacityNoCSITNonBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    Convex ℝ (operationalCapacityNoCSITNonBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) := by
  rw [operationalCapacityNoCSITNonBlind_def]
  refine convex_closure_achievable_noCSIT
    (fun (e : NoCSITNonBlindEncoder _ _ _) ↦ e.toDelayedCSITNonBlindEncoder)
    (fun {n k₁ k₂ _ _ _ _} _hk eA eB ↦
      ⟨fun t w₁c w₁u w₂c w₂u e₁ e₂ ↦ if ht : t.1 < k₁ then
        eA.encode ⟨t.1, ht⟩ (blockSliceL w₁c) (blockSliceL w₁u)
          (blockSliceL w₂c) (blockSliceL w₂u) (blockSliceL e₁) (blockSliceL e₂)
      else eB.encode ⟨t.1 - k₁, by omega⟩ (blockSliceR w₁c) (blockSliceR w₁u)
        (blockSliceR w₂c) (blockSliceR w₂u) (blockSliceR e₁) (blockSliceR e₂)⟩)
    ?_ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  intro _ k₁ _ _ _ _ _ hk eA eB w₁ w₂ g
  ext t; rw [concatDelayedEnc_transmittedWord_apply]
  repeat rw [NoCSITNonBlindEncoder.transmittedWord_toDelayedCSITNonBlindEncoder]
  by_cases ht : t.1 < k₁ <;> simp [ht]

/-- Operational time-sharing convexity of `operationalCapacityOneSidedDelayedCSITBlind`. -/
theorem convex_operationalCapacityOneSidedDelayedCSITBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    Convex ℝ (operationalCapacityOneSidedDelayedCSITBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) := by
  rw [operationalCapacityOneSidedDelayedCSITBlind_def]
  refine convex_closure_achievable_oneSided
    (fun (e : OneSidedDelayedCSITBlindEncoder _ _ _) ↦
      e.toDelayedCSITBlindEncoder.toDelayedCSITNonBlindEncoder)
    (fun {n k₁ k₂ _ _ _ _} hk eA eB ↦
      ⟨fun t w₁ w₂ sp₁ ↦ if ht : t.1 < k₁ then
        eA.encode ⟨t.1, ht⟩ (blockSliceL w₁) (blockSliceL w₂) (blockPrefixL hk ht sp₁)
      else eB.encode ⟨t.1 - k₁, by omega⟩ (blockSliceR w₁) (blockSliceR w₂)
        (blockPrefixR hk ht sp₁)⟩)
    ?_ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  intro _ k₁ _ _ _ _ _ hk eA eB w₁ w₂ g
  ext t; rw [concatDelayedEnc_transmittedWord_apply]
  repeat rw [DelayedCSITBlindEncoder.transmittedWord_toDelayedCSITNonBlindEncoder]
  repeat rw [OneSidedDelayedCSITBlindEncoder.transmittedWord_toDelayedCSITBlindEncoder]
  by_cases ht : t.1 < k₁ <;> simp [ht]

/-- Operational time-sharing convexity of `operationalCapacityOneSidedDelayedCSITSemiBlind`. -/
theorem convex_operationalCapacityOneSidedDelayedCSITSemiBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    Convex ℝ (operationalCapacityOneSidedDelayedCSITSemiBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) := by
  rw [operationalCapacityOneSidedDelayedCSITSemiBlind_def]
  refine convex_closure_achievable_oneSided
    (fun (e : OneSidedDelayedCSITSemiBlindEncoder _ _ _) ↦
      e.toOneSidedDelayedCSITNonBlindEncoder.toDelayedCSITNonBlindEncoder)
    (fun {n k₁ k₂ _ _ _ _} hk eA eB ↦
      ⟨fun t w₁c w₁u w₂ e₂ sp₁ ↦ if ht : t.1 < k₁ then
        eA.encode ⟨t.1, ht⟩ (blockSliceL w₁c) (blockSliceL w₁u) (blockSliceL w₂)
          (blockSliceL e₂) (blockPrefixL hk ht sp₁)
      else eB.encode ⟨t.1 - k₁, by omega⟩ (blockSliceR w₁c) (blockSliceR w₁u) (blockSliceR w₂)
        (blockSliceR e₂) (blockPrefixR hk ht sp₁)⟩)
    ?_ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  intro _ k₁ _ _ _ _ _ hk eA eB w₁ w₂ g
  ext t; rw [concatDelayedEnc_transmittedWord_apply]
  repeat rw [OneSidedDelayedCSITNonBlindEncoder.transmittedWord_toDelayedCSITNonBlindEncoder]
  repeat rw
    [OneSidedDelayedCSITSemiBlindEncoder.transmittedWord_toOneSidedDelayedCSITNonBlindEncoder]
  by_cases ht : t.1 < k₁ <;> simp [ht]

/-- Operational time-sharing convexity of `operationalCapacityOneSidedDelayedCSITNonBlind`. -/
theorem convex_operationalCapacityOneSidedDelayedCSITNonBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    Convex ℝ (operationalCapacityOneSidedDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) := by
  rw [operationalCapacityOneSidedDelayedCSITNonBlind_def]
  refine convex_closure_achievable_oneSided
    (fun (e : OneSidedDelayedCSITNonBlindEncoder _ _ _) ↦ e.toDelayedCSITNonBlindEncoder)
    (fun {n k₁ k₂ _ _ _ _} hk eA eB ↦
      ⟨fun t w₁c w₁u w₂c w₂u e₁ e₂ sp₁ ↦ if ht : t.1 < k₁ then
        eA.encode ⟨t.1, ht⟩ (blockSliceL w₁c) (blockSliceL w₁u)
          (blockSliceL w₂c) (blockSliceL w₂u) (blockSliceL e₁) (blockSliceL e₂)
          (blockPrefixL hk ht sp₁)
      else eB.encode ⟨t.1 - k₁, by omega⟩ (blockSliceR w₁c) (blockSliceR w₁u)
        (blockSliceR w₂c) (blockSliceR w₂u) (blockSliceR e₁) (blockSliceR e₂)
        (blockPrefixR hk ht sp₁)⟩)
    ?_ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  intro _ k₁ _ _ _ _ _ hk eA eB w₁ w₂ g
  ext t; rw [concatDelayedEnc_transmittedWord_apply]
  repeat rw [OneSidedDelayedCSITNonBlindEncoder.transmittedWord_toDelayedCSITNonBlindEncoder]
  by_cases ht : t.1 < k₁ <;> simp [ht]

/-- Operational time-sharing convexity of `operationalCapacityDelayedCSITBlind`. -/
theorem convex_operationalCapacityDelayedCSITBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    Convex ℝ (operationalCapacityDelayedCSITBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) := by
  rw [operationalCapacityDelayedCSITBlind_def]
  refine convex_closure_achievable_delayed
    (fun (e : DelayedCSITBlindEncoder _ _ _) ↦ e.toDelayedCSITNonBlindEncoder)
    (fun {n k₁ k₂ _ _ _ _} hk eA eB ↦
      ⟨fun t w₁ w₂ sp₁ sp₂ ↦ if ht : t.1 < k₁ then
        eA.encode ⟨t.1, ht⟩ (blockSliceL w₁) (blockSliceL w₂)
          (blockPrefixL hk ht sp₁) (blockPrefixL hk ht sp₂)
      else eB.encode ⟨t.1 - k₁, by omega⟩ (blockSliceR w₁) (blockSliceR w₂)
        (blockPrefixR hk ht sp₁) (blockPrefixR hk ht sp₂)⟩)
    ?_ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  intro _ k₁ _ _ _ _ _ hk eA eB w₁ w₂ g
  ext t; rw [concatDelayedEnc_transmittedWord_apply]
  repeat rw [DelayedCSITBlindEncoder.transmittedWord_toDelayedCSITNonBlindEncoder]
  by_cases ht : t.1 < k₁ <;> simp [ht]

/-- Operational time-sharing convexity of `operationalCapacityDelayedCSITSemiBlindRx2`. -/
theorem convex_operationalCapacityDelayedCSITSemiBlindRx2 (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    Convex ℝ (operationalCapacityDelayedCSITSemiBlindRx2 δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) := by
  rw [operationalCapacityDelayedCSITSemiBlindRx2_def]
  refine convex_closure_achievable_delayed
    (fun (e : DelayedCSITSemiBlindRx2Encoder _ _ _) ↦ e.toDelayedCSITNonBlindEncoder)
    (fun {n k₁ k₂ _ _ _ _} hk eA eB ↦
      ⟨fun t w₁c w₁u w₂ e₂ sp₁ sp₂ ↦ if ht : t.1 < k₁ then
        eA.encode ⟨t.1, ht⟩ (blockSliceL w₁c) (blockSliceL w₁u) (blockSliceL w₂)
          (blockSliceL e₂) (blockPrefixL hk ht sp₁) (blockPrefixL hk ht sp₂)
      else eB.encode ⟨t.1 - k₁, by omega⟩ (blockSliceR w₁c) (blockSliceR w₁u) (blockSliceR w₂)
        (blockSliceR e₂) (blockPrefixR hk ht sp₁) (blockPrefixR hk ht sp₂)⟩)
    ?_ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  intro _ k₁ _ _ _ _ _ hk eA eB w₁ w₂ g
  ext t; rw [concatDelayedEnc_transmittedWord_apply]
  repeat rw [DelayedCSITSemiBlindRx2Encoder.transmittedWord_toDelayedCSITNonBlindEncoder]
  by_cases ht : t.1 < k₁ <;> simp [ht]

/-- Operational time-sharing convexity of `operationalCapacityDelayedCSITNonBlind`. -/
theorem convex_operationalCapacityDelayedCSITNonBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    Convex ℝ (operationalCapacityDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) := by
  rw [operationalCapacityDelayedCSITNonBlind_def]
  exact convex_closure_achievable_delayed (fun e ↦ e) (fun hk ↦ concatDelayedEnc hk)
    (fun _ _ _ _ _ _ ↦ rfl) δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1

end Papers.arxiv_2105_00323

end
