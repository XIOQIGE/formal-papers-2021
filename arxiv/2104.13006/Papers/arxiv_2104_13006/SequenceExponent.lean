module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lei Shang and Min Wu,
"On the exponent of convergence of Engel series", arXiv:2104.13006 (v1),
https://arxiv.org/abs/2104.13006. Original paper copyright (c) 2021 Lei Shang and Min Wu,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.PSeries

/-!
# Exponent of Convergence of Integer Sequences and Bounded Monotone Tuples

This module formalizes under standard Lean axioms the sequence-level analytic and combinatorial
foundations for Lei Shang and Min Wu, *On the exponent of convergence of Engel series*
(`arXiv:2104.13006v1`):

1. **Exponent of convergence (`Papers.arxiv_2104_13006.seqConvExp`)**: For a `1`-indexed sequence
   `a : ℕ → ℕ`, the infimum in `ℝ≥0∞` of exponents `s : ℝ≥0` for which
   `∑ n, (a (n + 1) : ℝ) ^ (-s)` converges, together with summability/divergence characterizations,
   antitonicity, invariance under eventual equality, and invariance under bounded additive
   perturbations.
2. **Pólya–Szegő growth-rate formula**: Equality between `Papers.arxiv_2104_13006.seqConvExp a` and
   the upper limit `limsup_{n → ∞} (log n / log (a n))` for non-decreasing integer sequences, both
   in the real quotient form under `2 ≤ a n` and in the `ℝ≥0∞` quotient form under `1 ≤ a n`.
3. **Bounded monotone integer tuples (`engelBoundedTuples`)**: Enumeration of
   non-decreasing tuples `(d₁, …, dₙ)` with `2 ≤ dᵢ ≤ M`, establishing cardinality
   `Nat.choose (n + M - 2) n` and the factorial identity `card * (n! * (M - 2)!) = (n + M - 2)!`.

## Main declarations

- `Papers.arxiv_2104_13006.seqConvExp`, `Papers.arxiv_2104_13006.seqConvExp_def`: Exponent of
  convergence of a `1`-indexed integer sequence `a : ℕ → ℕ`.
- `Papers.arxiv_2104_13006.seqConvExp_le_of_summable`,
  `Papers.arxiv_2104_13006.summable_of_seqConvExp_lt`,
  `Papers.arxiv_2104_13006.not_summable_of_lt_seqConvExp`: Threshold characterizations relating
  `Papers.arxiv_2104_13006.seqConvExp a` to convergence and divergence of
  `∑ n, (a (n + 1) : ℝ) ^ (-s)`.
- `Papers.arxiv_2104_13006.seqConvExp_anti`, `Papers.arxiv_2104_13006.seqConvExp_congr_eventually`,
  `Papers.arxiv_2104_13006.seqConvExp_eq_of_le_add_const`: Antitonicity, eventual-congruence
  invariance, and invariance under bounded additive perturbations `a n ≤ b n ≤ a n + C`.
- `Papers.arxiv_2104_13006.seqConvExp_eq_limsup_log_div_log`,
  `Papers.arxiv_2104_13006.seqConvExp_eq_limsup_ennreal_log_div`: Pólya–Szegő growth-rate formulas
  for non-decreasing sequences.
- `Papers.arxiv_2104_13006.engelBoundedTuples`, `Papers.arxiv_2104_13006.engelBoundedTuples_def`,
  `Papers.arxiv_2104_13006.mem_engelBoundedTuples`: Finite set of monotone `n`-tuples in
  `{2, …, M}` and its membership characterization.
- `Papers.arxiv_2104_13006.card_engelBoundedTuples`,
  `Papers.arxiv_2104_13006.card_engelBoundedTuples_mul_factorial`: Binomial-coefficient and
  factorial formulas for `(Papers.arxiv_2104_13006.engelBoundedTuples n M).card`.

## Source correspondence

- `main.tex` (`arXiv:2104.13006v1`), Section 1, lines 80–90:
  definition of the exponent of convergence `λ({a_n})` (`Papers.arxiv_2104_13006.seqConvExp`) and
  Eq. (1) (`Papers.arxiv_2104_13006.seqConvExp_eq_limsup_log_div_log`,
  `Papers.arxiv_2104_13006.seqConvExp_eq_limsup_ennreal_log_div`).
- `main.tex` (`arXiv:2104.13006v1`), Section 3, lines 341–348:
  bounded-perturbation and eventual-tail invariance
  (`Papers.arxiv_2104_13006.seqConvExp_eq_of_le_add_const`,
  `Papers.arxiv_2104_13006.seqConvExp_congr_eventually`) used in Theorem 3.2.
- `main.tex` (`arXiv:2104.13006v1`), Section 4, lines 601–605:
  combinatorial count `N_n(M)` in Eq. (9) (`Papers.arxiv_2104_13006.engelBoundedTuples`,
  `Papers.arxiv_2104_13006.card_engelBoundedTuples`,
  `Papers.arxiv_2104_13006.card_engelBoundedTuples_mul_factorial`).
-/

@[expose] public section

open Real
open scoped NNReal ENNReal

namespace Papers.arxiv_2104_13006

/-! ### Exponent of convergence of a 1-indexed sequence -/

/-- The exponent of convergence in `ℝ≥0∞` of a `1`-indexed sequence `a : ℕ → ℕ`, defined as the
infimum of `s : ℝ≥0` such that `∑ n : ℕ, (a (n + 1) : ℝ) ^ (-(s : ℝ))` is summable. -/
noncomputable def seqConvExp (a : ℕ → ℕ) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : Summable (fun n : ℕ ↦ (a (n + 1) : ℝ) ^ (-(s : ℝ)))), (s : ℝ≥0∞)

/-- Unfolding equation for `Real.seqConvExp`. -/
theorem seqConvExp_def (a : ℕ → ℕ) :
    seqConvExp a =
      ⨅ (s : ℝ≥0) (_ : Summable (fun n : ℕ ↦ (a (n + 1) : ℝ) ^ (-(s : ℝ)))), (s : ℝ≥0∞) :=
  rfl

/-- If `∑ n, (a (n + 1) : ℝ) ^ (-s)` is summable for `s : ℝ≥0`, then `seqConvExp a ≤ s`. -/
theorem seqConvExp_le_of_summable {a : ℕ → ℕ} {s : ℝ≥0}
    (h : Summable (fun n : ℕ ↦ (a (n + 1) : ℝ) ^ (-(s : ℝ)))) : seqConvExp a ≤ s :=
  iInf₂_le s h

/-- If `1 ≤ a n` for all `n ≥ 1` and `seqConvExp a < s`, then `∑ n, (a (n + 1) : ℝ) ^ (-s)` is
summable. -/
theorem summable_of_seqConvExp_lt {a : ℕ → ℕ} {s : ℝ≥0} (ha : ∀ n ≥ 1, 1 ≤ a n)
    (h : seqConvExp a < s) : Summable (fun n : ℕ ↦ (a (n + 1) : ℝ) ^ (-(s : ℝ))) := by
  rw [seqConvExp_def, iInf_lt_iff] at h
  obtain ⟨t, ht⟩ := h
  rw [iInf_lt_iff] at ht
  obtain ⟨ht_sum, hts⟩ := ht
  have hts_real : (t : ℝ) < (s : ℝ) := by exact_mod_cast hts
  refine ht_sum.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  have ha1 : (1 : ℝ) ≤ (a (n + 1) : ℝ) := by exact_mod_cast ha (n + 1) (Nat.le_add_left 1 n)
  exact rpow_le_rpow_of_exponent_le ha1 (neg_le_neg hts_real.le)

/-- If `(s : ℝ≥0∞) < seqConvExp a`, then `∑ n, (a (n + 1) : ℝ) ^ (-s)` is not summable. -/
theorem not_summable_of_lt_seqConvExp {a : ℕ → ℕ} {s : ℝ≥0} (h : (s : ℝ≥0∞) < seqConvExp a) :
    ¬ Summable (fun n : ℕ ↦ (a (n + 1) : ℝ) ^ (-(s : ℝ))) :=
  fun hs ↦ h.not_ge (seqConvExp_le_of_summable hs)

/-- Antitonicity of `Real.seqConvExp`: if `1 ≤ a n ≤ b n` for all `n ≥ 1`, then
`seqConvExp b ≤ seqConvExp a`. -/
theorem seqConvExp_anti {a b : ℕ → ℕ} (ha : ∀ n ≥ 1, 1 ≤ a n) (hab : ∀ n ≥ 1, a n ≤ b n) :
    seqConvExp b ≤ seqConvExp a := by
  refine le_iInf₂ fun s hs ↦ seqConvExp_le_of_summable ?_
  refine hs.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  have ha_pos : (0 : ℝ) < (a (n + 1) : ℝ) := by
    have : 1 ≤ a (n + 1) := ha (n + 1) (Nat.le_add_left 1 n)
    positivity
  have hab_n : (a (n + 1) : ℝ) ≤ (b (n + 1) : ℝ) := by
    exact_mod_cast hab (n + 1) (Nat.le_add_left 1 n)
  exact rpow_le_rpow_of_nonpos ha_pos hab_n (neg_nonpos.mpr s.coe_nonneg)

/-- Two sequences that agree eventually have the same exponent of convergence. -/
theorem seqConvExp_congr_eventually {a b : ℕ → ℕ} (h : ∀ᶠ n in Filter.atTop, a n = b n) :
    seqConvExp a = seqConvExp b := by
  have hshift : ∀ᶠ n in Filter.atTop, a (n + 1) = b (n + 1) :=
    (Filter.tendsto_add_atTop_nat 1).eventually h
  refine iInf_congr fun s ↦ iInf_congr_Prop ?_ fun _ ↦ rfl
  exact summable_congr_atTop (hshift.mono fun n hn ↦ by dsimp only; rw [hn])

/-- Invariance of `Real.seqConvExp` under bounded additive perturbations: if `1 ≤ a n` and
`a n ≤ b n ≤ a n + C` for all `n ≥ 1`, then `seqConvExp b = seqConvExp a`. -/
theorem seqConvExp_eq_of_le_add_const {a b : ℕ → ℕ} (C : ℕ) (ha : ∀ n ≥ 1, 1 ≤ a n)
    (h1 : ∀ n ≥ 1, a n ≤ b n) (h2 : ∀ n ≥ 1, b n ≤ a n + C) : seqConvExp b = seqConvExp a := by
  refine le_antisymm (seqConvExp_anti ha h1) (le_iInf₂ fun s hs ↦ seqConvExp_le_of_summable ?_)
  have hc_pos : (0 : ℝ) < (C : ℝ) + 1 := by positivity
  refine (hs.mul_left (((C : ℝ) + 1) ^ (s : ℝ))).of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  have ha1 : 1 ≤ a (n + 1) := ha (n + 1) (Nat.le_add_left 1 n)
  have hb_le : b (n + 1) ≤ (C + 1) * a (n + 1) := by
    have := h2 (n + 1) (Nat.le_add_left 1 n)
    nlinarith
  have ha_pos : (0 : ℝ) < (a (n + 1) : ℝ) := by positivity
  have hb_pos : (0 : ℝ) < (b (n + 1) : ℝ) := by
    have : 1 ≤ b (n + 1) := ha1.trans (h1 (n + 1) (Nat.le_add_left 1 n))
    positivity
  have hmul : (((C : ℝ) + 1) * (a (n + 1) : ℝ)) ^ (-(s : ℝ)) ≤ (b (n + 1) : ℝ) ^ (-(s : ℝ)) := by
    refine rpow_le_rpow_of_nonpos hb_pos ?_ (neg_nonpos.mpr s.coe_nonneg)
    exact_mod_cast hb_le
  rw [mul_rpow hc_pos.le ha_pos.le, rpow_neg hc_pos.le] at hmul
  have hc_pow_pos : 0 < ((C : ℝ) + 1) ^ (s : ℝ) := rpow_pos_of_pos hc_pos _
  exact (inv_mul_le_iff₀ hc_pow_pos).mp hmul

/-! ### Pólya–Szegő growth-rate formula -/

private lemma log_le_of_summable_rpow {a : ℕ → ℕ} (ha : ∀ n ≥ 1, 2 ≤ a n)
    (hmono : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → a m ≤ a n) {s : ℝ≥0}
    (hs : Summable (fun n : ℕ ↦ (a (n + 1) : ℝ) ^ (-(s : ℝ)))) :
    0 < (s : ℝ) ∧
      ∃ S : ℝ, 0 < S ∧ ∀ n : ℕ, 1 ≤ n → Real.log n ≤ Real.log S + (s : ℝ) * Real.log (a n) := by
  have hs_pos : 0 < (s : ℝ) := by
    rcases eq_or_lt_of_le s.coe_nonneg with hs0 | hs_pos
    · exfalso
      have h1 : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
        simpa [← hs0] using hs
      exact zero_ne_one (tendsto_nhds_unique h1.tendsto_atTop_zero tendsto_const_nhds)
    · exact hs_pos
  refine ⟨hs_pos, ∑' j : ℕ, (a (j + 1) : ℝ) ^ (-(s : ℝ)), ?_, ?_⟩
  · have h0 : (0 : ℝ) < (a 1 : ℝ) ^ (-(s : ℝ)) := by
      have : 2 ≤ a 1 := ha 1 le_rfl
      positivity
    exact h0.trans_le (hs.le_tsum 0 fun k _ ↦ by positivity)
  · intro n hn
    have han2 : 2 ≤ a n := ha n hn
    have han_pos : (0 : ℝ) < (a n : ℝ) := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsum : (n : ℝ) * (a n : ℝ) ^ (-(s : ℝ)) ≤ ∑' j : ℕ, (a (j + 1) : ℝ) ^ (-(s : ℝ)) := by
      calc
        (n : ℝ) * (a n : ℝ) ^ (-(s : ℝ))
            = ∑ _j ∈ Finset.range n, (a n : ℝ) ^ (-(s : ℝ)) := by
              simp
        _ ≤ ∑ j ∈ Finset.range n, (a (j + 1) : ℝ) ^ (-(s : ℝ)) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj_lt : j < n := Finset.mem_range.mp hj
              have haj_pos : (0 : ℝ) < (a (j + 1) : ℝ) := by
                have : 2 ≤ a (j + 1) := ha (j + 1) (Nat.le_add_left 1 j)
                positivity
              have haj_le : (a (j + 1) : ℝ) ≤ (a n : ℝ) := by
                exact_mod_cast hmono (Nat.le_add_left 1 j) hj_lt
              exact rpow_le_rpow_of_nonpos haj_pos haj_le (neg_nonpos.mpr s.coe_nonneg)
        _ ≤ ∑' j : ℕ, (a (j + 1) : ℝ) ^ (-(s : ℝ)) :=
              hs.sum_le_tsum (Finset.range n) fun _ _ ↦ by positivity
    rw [rpow_neg han_pos.le, ← div_eq_mul_inv] at hsum
    have hpow_pos : 0 < (a n : ℝ) ^ (s : ℝ) := rpow_pos_of_pos han_pos _
    have hmul : (n : ℝ) ≤ (∑' j : ℕ, (a (j + 1) : ℝ) ^ (-(s : ℝ))) * (a n : ℝ) ^ (s : ℝ) :=
      (div_le_iff₀ hpow_pos).mp hsum
    have hS_pos : 0 < ∑' j : ℕ, (a (j + 1) : ℝ) ^ (-(s : ℝ)) := by
      have : (0 : ℝ) < (a 1 : ℝ) ^ (-(s : ℝ)) := by
        have : 2 ≤ a 1 := ha 1 le_rfl
        positivity
      exact this.trans_le (hs.le_tsum 0 fun k _ ↦ by positivity)
    calc
      Real.log n ≤
          Real.log ((∑' j : ℕ, (a (j + 1) : ℝ) ^ (-(s : ℝ))) * (a n : ℝ) ^ (s : ℝ)) :=
        Real.log_le_log hn_pos hmul
      _ = Real.log (∑' j : ℕ, (a (j + 1) : ℝ) ^ (-(s : ℝ))) +
            Real.log ((a n : ℝ) ^ (s : ℝ)) :=
        Real.log_mul hS_pos.ne' hpow_pos.ne'
      _ = Real.log (∑' j : ℕ, (a (j + 1) : ℝ) ^ (-(s : ℝ))) + (s : ℝ) * Real.log (a n) := by
        rw [Real.log_rpow han_pos]

private lemma limsup_log_div_log_le_seqConvExp {a : ℕ → ℕ} (ha : ∀ n ≥ 1, 2 ≤ a n)
    (hmono : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → a m ≤ a n) :
    Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (Real.log n / Real.log (a n))) Filter.atTop ≤
      seqConvExp a := by
  refine le_iInf₂ fun s hs ↦ ?_
  obtain ⟨hs_pos, S, _hS_pos, hlog⟩ := log_le_of_summable_rpow ha hmono hs
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_real : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hev_log : ∀ᶠ n : ℕ in Filter.atTop,
      (((s : ℝ) + (ε : ℝ)) * Real.log S) / (ε : ℝ) ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ENNReal.ofReal (Real.log n / Real.log (a n)) ≤ (s : ℝ≥0∞) + (ε : ℝ≥0∞) := by
    filter_upwards [Filter.eventually_ge_atTop 1, hev_log] with n hn1 hn_log
    have h1 : Real.log n ≤ Real.log S + (s : ℝ) * Real.log (a n) := hlog n hn1
    have h2 : ((s : ℝ) + (ε : ℝ)) * Real.log S ≤ Real.log n * (ε : ℝ) :=
      (div_le_iff₀ hε_real).mp hn_log
    have h3 : (s : ℝ) * Real.log S ≤ (s : ℝ) * ((ε : ℝ) * Real.log (a n)) := by
      nlinarith
    have h4 : Real.log S ≤ (ε : ℝ) * Real.log (a n) :=
      le_of_mul_le_mul_left h3 hs_pos
    have han_gt1 : (1 : ℝ) < (a n : ℝ) := by
      have : 2 ≤ a n := ha n hn1
      exact_mod_cast Nat.lt_of_lt_of_le one_lt_two this
    have hlog_an_pos : 0 < Real.log (a n) := Real.log_pos han_gt1
    have hdiv : Real.log n / Real.log (a n) ≤ (s : ℝ) + (ε : ℝ) :=
      (div_le_iff₀ hlog_an_pos).mpr (by linarith)
    calc
      ENNReal.ofReal (Real.log n / Real.log (a n)) ≤ ENNReal.ofReal ((s : ℝ) + (ε : ℝ)) :=
        ENNReal.ofReal_le_ofReal hdiv
      _ = (s : ℝ≥0∞) + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add s.coe_nonneg ε.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_coe_nnreal]
  exact Filter.limsup_le_of_le (h := hev)

private lemma seqConvExp_le_limsup_log_div_log {a : ℕ → ℕ} (ha : ∀ n ≥ 1, 2 ≤ a n) :
    seqConvExp a ≤
      Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (Real.log n / Real.log (a n))) Filter.atTop := by
  set L := Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (Real.log n / Real.log (a n))) Filter.atTop
  rcases eq_top_or_lt_top L with hL | hL
  · exact hL ▸ le_top
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    set r : ℝ≥0 := L.toNNReal
    have hLr : L = (r : ℝ≥0∞) := (ENNReal.coe_toNNReal hL.ne).symm
    rw [hLr, ← ENNReal.coe_add]
    refine seqConvExp_le_of_summable ?_
    set s : ℝ := ((r + ε : ℝ≥0) : ℝ)
    set t : ℝ := (r : ℝ) + (ε : ℝ) / 2 with ht_def
    have hε_real : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := r.coe_nonneg
    have ht_pos : 0 < t := by positivity
    have hrt : (r : ℝ) < t := by linarith [ht_def]
    have hts : t < s := by
      have hs_eq : s = (r : ℝ) + (ε : ℝ) := NNReal.coe_add r ε
      linarith [ht_def, hs_eq]
    have hs_pos : 0 < s := ht_pos.trans hts
    have hL_lt : L < ENNReal.ofReal t := by
      rw [hLr, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr hrt
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        ENNReal.ofReal (Real.log n / Real.log (a n)) < ENNReal.ofReal t :=
      Filter.eventually_lt_of_limsup_lt hL_lt
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    have hp_lt : -(s / t) < -1 := by
      have : 1 < s / t := (one_lt_div ht_pos).mpr hts
      linarith
    have hp_sum : Summable (fun m : ℕ ↦ (m : ℝ) ^ (-(s / t))) :=
      (Real.summable_nat_rpow (p := -(s / t))).mpr hp_lt
    have hp_shift : Summable (fun k : ℕ ↦ ((k + (N + 1) : ℕ) : ℝ) ^ (-(s / t))) :=
      (summable_nat_add_iff (N + 1)).mpr hp_sum
    have ha_shift : Summable (fun k : ℕ ↦ (a (k + N + 1) : ℝ) ^ (-s)) := by
      refine hp_shift.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
      set n : ℕ := k + (N + 1)
      have hnN : N ≤ n := by omega
      have hn1 : 1 ≤ n := by omega
      have hlt_ofReal : ENNReal.ofReal (Real.log n / Real.log (a n)) < ENNReal.ofReal t :=
        hN n hnN
      have hdiv_lt : Real.log n / Real.log (a n) < t := by
        contrapose! hlt_ofReal
        exact ENNReal.ofReal_le_ofReal hlt_ofReal
      have han_gt1 : (1 : ℝ) < (a n : ℝ) := by
        have : 2 ≤ a n := ha n hn1
        exact_mod_cast Nat.lt_of_lt_of_le one_lt_two this
      have hlog_an_pos : 0 < Real.log (a n) := Real.log_pos han_gt1
      have hlog_lt : Real.log n < t * Real.log (a n) := (div_lt_iff₀ hlog_an_pos).mp hdiv_lt
      have hexp_le : -s * Real.log (a n) ≤ -(s / t) * Real.log n := by
        have : s / t * Real.log n ≤ s * Real.log (a n) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ ht_pos]
          nlinarith
        linarith
      have han_pos : (0 : ℝ) < (a n : ℝ) := by positivity
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hfun : a (k + N + 1) = a n := congrArg a (by omega)
      rw [hfun, rpow_def_of_pos han_pos, rpow_def_of_pos hn_pos]
      exact Real.exp_le_exp.mpr (by simpa [mul_comm] using hexp_le)
    have ha_sum : Summable (fun k : ℕ ↦ (a (k + 1) : ℝ) ^ (-s)) := by
      refine (summable_nat_add_iff N).mp ?_
      simpa [Nat.add_right_comm] using ha_shift
    exact ha_sum

/-- Pólya–Szegő growth-rate formula for the exponent of convergence: for a non-decreasing sequence
`a : ℕ → ℕ` with `2 ≤ a n` for all `n ≥ 1`, `seqConvExp a` equals
`limsup_{n → ∞} ENNReal.ofReal (log n / log (a n))`. -/
theorem seqConvExp_eq_limsup_log_div_log {a : ℕ → ℕ} (ha : ∀ n ≥ 1, 2 ≤ a n)
    (hmono : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → a m ≤ a n) :
    seqConvExp a =
      Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (Real.log n / Real.log (a n))) Filter.atTop :=
  le_antisymm (seqConvExp_le_limsup_log_div_log ha) (limsup_log_div_log_le_seqConvExp ha hmono)

/-- Extended-real Pólya–Szegő growth-rate formula: for a non-decreasing sequence `a : ℕ → ℕ` with
`1 ≤ a n` for all `n ≥ 1`, `seqConvExp a` equals
`limsup_{n → ∞} (ENNReal.ofReal (log n) / ENNReal.ofReal (log (a n)))`. -/
theorem seqConvExp_eq_limsup_ennreal_log_div {a : ℕ → ℕ} (ha : ∀ n ≥ 1, 1 ≤ a n)
    (hmono : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → a m ≤ a n) :
    seqConvExp a =
      Filter.limsup
        (fun n : ℕ ↦ ENNReal.ofReal (Real.log n) / ENNReal.ofReal (Real.log (a n)))
        Filter.atTop := by
  by_cases h_all_one : ∀ n ≥ 1, a n = 1
  · have h_lhs : seqConvExp a = ⊤ := by
      rw [seqConvExp_def, eq_top_iff]
      refine le_iInf₂ fun s hs ↦ False.elim ?_
      have h1 : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
        refine hs.congr fun n ↦ ?_
        rw [h_all_one (n + 1) (Nat.le_add_left 1 n), Nat.cast_one, one_rpow]
      exact zero_ne_one (tendsto_nhds_unique h1.tendsto_atTop_zero tendsto_const_nhds)
    have h_rhs :
        Filter.limsup
          (fun n : ℕ ↦ ENNReal.ofReal (Real.log n) / ENNReal.ofReal (Real.log (a n)))
          Filter.atTop = ⊤ := by
      have hev : ∀ᶠ n : ℕ in Filter.atTop,
          ENNReal.ofReal (Real.log n) / ENNReal.ofReal (Real.log (a n)) = ⊤ := by
        filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
        have han1 : a n = 1 := h_all_one n (by omega)
        have hlog_pos : 0 < Real.log (n : ℝ) := by
          refine Real.log_pos ?_
          exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hn2
        have hnum_ne : ENNReal.ofReal (Real.log n) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr hlog_pos).ne'
        rw [han1, Nat.cast_one, Real.log_one, ENNReal.ofReal_zero, ENNReal.div_zero hnum_ne]
      rw [Filter.limsup_congr hev, Filter.limsup_const]
    exact h_lhs.trans h_rhs.symm
  · push Not at h_all_one
    obtain ⟨N, hN1, hNa⟩ := h_all_one
    have hN2 : 2 ≤ a N := by
      have := ha N hN1
      omega
    let b : ℕ → ℕ := fun n ↦ max 2 (a n)
    have hb2 : ∀ n ≥ 1, 2 ≤ b n := fun n _ ↦ le_max_left 2 (a n)
    have hb_mono : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → b m ≤ b n :=
      fun m n hm hmn ↦ max_le_max_left 2 (hmono hm hmn)
    have hab_ev : ∀ᶠ n in Filter.atTop, a n = b n := by
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have han2 : 2 ≤ a n := hN2.trans (hmono hN1 hn)
      exact (max_eq_right han2).symm
    rw [seqConvExp_congr_eventually hab_ev, seqConvExp_eq_limsup_log_div_log hb2 hb_mono]
    refine Filter.limsup_congr ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have han2 : 2 ≤ a n := hN2.trans (hmono hN1 hn)
    have hbn : b n = a n := max_eq_right han2
    have hlog_pos : 0 < Real.log (a n) := by
      refine Real.log_pos ?_
      exact_mod_cast Nat.lt_of_lt_of_le one_lt_two han2
    rw [hbn, ENNReal.ofReal_div_of_pos hlog_pos]

/-! ### Combinatorial count of bounded monotone tuples -/

/-- The finite set of non-decreasing `n`-tuples `σ : Fin n → ℕ` whose entries satisfy
`2 ≤ σ i ≤ M`. -/
def engelBoundedTuples (n M : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 2 M).filter Monotone

/-- Unfolding equation for `Real.engelBoundedTuples`. -/
theorem engelBoundedTuples_def (n M : ℕ) :
    engelBoundedTuples n M =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 2 M).filter Monotone :=
  rfl

/-- Membership characterization for `Real.engelBoundedTuples`. -/
@[simp, grind =]
theorem mem_engelBoundedTuples {n M : ℕ} {σ : Fin n → ℕ} :
    σ ∈ engelBoundedTuples n M ↔ (∀ i : Fin n, 2 ≤ σ i ∧ σ i ≤ M) ∧ Monotone σ := by
  simp [engelBoundedTuples]

private lemma card_engelBoundedTuples_two (k : ℕ) :
    (engelBoundedTuples (k + 1) 2).card = 1 := by
  have h_eq : engelBoundedTuples (k + 1) 2 = {fun _ : Fin (k + 1) ↦ 2} := by
    ext σ
    simp only [mem_engelBoundedTuples, Finset.mem_singleton, funext_iff]
    refine ⟨fun ⟨hb, _⟩ i ↦ by have := hb i; omega, fun h ↦ ⟨fun i ↦ by rw [h i]; omega, ?_⟩⟩
    intro i j _
    rw [h i, h j]
  rw [h_eq, Finset.card_singleton]

private lemma card_engelBoundedTuples_one (d : ℕ) :
    (engelBoundedTuples 1 (d + 2)).card = d + 1 := by
  have hbij : (engelBoundedTuples 1 (d + 2)).card = (Finset.Icc 2 (d + 2)).card := by
    refine Finset.card_bij (fun σ _ ↦ σ 0) ?_ ?_ ?_
    · intro σ hσ
      exact Finset.mem_Icc.mpr ((mem_engelBoundedTuples.mp hσ).1 0)
    · intro σ₁ _ σ₂ _ h0
      ext i
      fin_cases i
      exact h0
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
      refine ⟨fun _ ↦ m, mem_engelBoundedTuples.mpr ⟨fun _ ↦ ⟨hm1, hm2⟩, fun _ _ _ ↦ le_rfl⟩, rfl⟩
  rw [hbij, Nat.card_Icc]
  omega

private lemma card_engelBoundedTuples_step (k d : ℕ) :
    (engelBoundedTuples (k + 2) (d + 3)).card =
      (engelBoundedTuples (k + 1) (d + 3)).card + (engelBoundedTuples (k + 2) (d + 2)).card := by
  classical
  have hsplit := (Finset.card_filter_add_card_filter_not
    (s := engelBoundedTuples (k + 2) (d + 3))
    (p := fun σ : Fin (k + 2) → ℕ ↦ σ (Fin.last (k + 1)) = d + 3)).symm
  rw [hsplit]
  congr 1
  · refine Finset.card_bij (fun σ _ ↦ Fin.init σ) ?_ ?_ ?_
    · intro σ hσ
      rcases Finset.mem_filter.mp hσ with ⟨hσ_mem, _⟩
      rcases mem_engelBoundedTuples.mp hσ_mem with ⟨hb, hmono⟩
      refine mem_engelBoundedTuples.mpr ⟨fun i ↦ hb i.castSucc, fun i j hij ↦ ?_⟩
      exact hmono (Fin.castSucc_le_castSucc_iff.mpr hij)
    · intro σ₁ hσ₁ σ₂ hσ₂ hinit
      have hlast₁ : σ₁ (Fin.last (k + 1)) = d + 3 := (Finset.mem_filter.mp hσ₁).2
      have hlast₂ : σ₂ (Fin.last (k + 1)) = d + 3 := (Finset.mem_filter.mp hσ₂).2
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · exact hlast₁.trans hlast₂.symm
      · exact congr_fun hinit j
    · intro τ hτ
      rcases mem_engelBoundedTuples.mp hτ with ⟨hb, hmono⟩
      refine ⟨Fin.snoc τ (d + 3), Finset.mem_filter.mpr ⟨?_, Fin.snoc_last _ _⟩, Fin.init_snoc _ _⟩
      refine mem_engelBoundedTuples.mpr ⟨?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp
        · simpa using hb j
      · intro i j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · intro _
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · simp
          · simpa using (hb i').2
        · refine Fin.lastCases (fun h_abs ↦ ?_) (fun i' hi'j' ↦ ?_) i
          · exact absurd (h_abs.trans_lt j'.castSucc_lt_last) (lt_irrefl _)
          · simpa using hmono (Fin.castSucc_le_castSucc_iff.mp hi'j')
  · have hnot : (engelBoundedTuples (k + 2) (d + 3)).filter
        (fun σ : Fin (k + 2) → ℕ ↦ ¬ σ (Fin.last (k + 1)) = d + 3) =
        engelBoundedTuples (k + 2) (d + 2) := by
      ext σ
      simp only [Finset.mem_filter, mem_engelBoundedTuples]
      refine ⟨fun ⟨⟨hb, hmono⟩, hne⟩ ↦ ⟨fun i ↦ ⟨(hb i).1, ?_⟩, hmono⟩,
        fun ⟨hb, hmono⟩ ↦ ⟨⟨fun i ↦ ⟨(hb i).1, (hb i).2.trans (Nat.le_succ _)⟩, hmono⟩, ?_⟩⟩
      · have hlast_le : σ (Fin.last (k + 1)) ≤ d + 2 := by
          have := (hb (Fin.last (k + 1))).2
          omega
        exact (hmono (Fin.le_last i)).trans hlast_le
      · have := (hb (Fin.last (k + 1))).2
        omega
    rw [hnot]

private lemma card_engelBoundedTuples_succ_add_two :
    ∀ k d : ℕ, (engelBoundedTuples (k + 1) (d + 2)).card = (k + 1 + d).choose (k + 1)
  | 0, d => by
      rw [card_engelBoundedTuples_one]
      simp [Nat.add_comm]
  | k + 1, 0 => by
      rw [card_engelBoundedTuples_two]
      simp
  | k + 1, d + 1 => by
      rw [card_engelBoundedTuples_step, card_engelBoundedTuples_succ_add_two k (d + 1),
        card_engelBoundedTuples_succ_add_two (k + 1) d]
      have h1 : k + 1 + (d + 1) = k + d + 2 := by omega
      have h2 : k + 1 + 1 + d = k + d + 2 := by omega
      have h3 : k + 1 + 1 + (d + 1) = k + d + 2 + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ (k + d + 2) (k + 1)]

/-- For `n ≥ 1` and `M ≥ 2`, the number of non-decreasing `n`-tuples in `{2, …, M}` equals
`Nat.choose (n + M - 2) n`. -/
theorem card_engelBoundedTuples {n M : ℕ} (hn : 1 ≤ n) (hM : 2 ≤ M) :
    (engelBoundedTuples n M).card = (n + M - 2).choose n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hM
  have hsub : k + 1 + (d + 2) - 2 = k + 1 + d := by omega
  rw [hsub, card_engelBoundedTuples_succ_add_two]

/-- Factorial form of the count of bounded monotone tuples: for `n ≥ 1` and `M ≥ 2`,
`(engelBoundedTuples n M).card * (n! * (M - 2)!) = (n + M - 2)!`. -/
theorem card_engelBoundedTuples_mul_factorial {n M : ℕ} (hn : 1 ≤ n) (hM : 2 ≤ M) :
    (engelBoundedTuples n M).card * (n.factorial * (M - 2).factorial) =
      (n + M - 2).factorial := by
  rw [card_engelBoundedTuples hn hM, ← Nat.mul_assoc]
  have hle : n ≤ n + M - 2 := by omega
  have hsub : n + M - 2 - n = M - 2 := by omega
  simpa [hsub] using Nat.choose_mul_factorial_mul_factorial hle

end Papers.arxiv_2104_13006

end
