module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cem M. Unsal, A. Yavuz Oruc, "Faster
   Quantum Concentration via Grover's Search", arXiv:2103.09818,
   https://arxiv.org/abs/2103.09818. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch
public import Papers.arxiv_2103_09818.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BBHT Unknown-Count Grover Search, All-Item Discovery, and Monte Carlo Amplification

This module formalizes the quantum search subroutines in Section 5
(`\label{section:quantumRouting}`) and Remark 2 (`\label{remark:monteCarlo}`) of Cem M. Unsal
and A. Yavuz Oruc, *Faster Quantum Concentration via Grover's Search* (`arXiv:2103.09818`),
built directly on `Cslib.Quantum.randomGrover`, `Cslib.Quantum.check`, and
`Cslib.Quantum.measure` from `CslibFrontier` under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2103_09818.quantumSearchTrial`: single verified `m`-query quantum search
  trial (`Cslib.Quantum.check (m - 1) (Cslib.Quantum.randomGrover N m)` followed by projective
  measurement `Cslib.Quantum.measure`).
- `Papers.arxiv_2103_09818.scaleTrial`: scale-`r` quantum block combining a `1`-query uniform
  check (handling `t > 3N/4`) with two `2^r`-query `randomGrover` check trials (`2 * 2^r + 1`
  queries, failure probability `≤ 25/64 < 1/2` once `2^r ≥ 2 √(N / t)`).
- `Papers.arxiv_2103_09818.ampGroverSearch`: Monte Carlo amplified doubling-schedule
  `GroverSearch` subroutine (`R` repetitions per scale up to `maxScale N`), returning
  `PMF (Option (Fin N) × ℕ)` with zero false positives.
- `Papers.arxiv_2103_09818.quantumFindAll`: iterative discovery of all marked items via
  `ampGroverSearch` and unmarking (`main.tex:594-603`), returning `PMF (Finset (Fin N) × ℕ)`.
- `Papers.arxiv_2103_09818.monteCarloReps`: Monte Carlo amplification repetition count
  `⌈ln (M / δ) / ln 2⌉ + 1` achieving failure probability `≤ δ / M` per call.

## Main results

- `Papers.arxiv_2103_09818.le_sum_regProb_run_randomGrover_of_weight`: BBHT unknown-count
  success bound `1/2 - 1/(4c) ≤ P_m` whenever `1 ≤ weight x ≤ 3N/4` and `c² N ≤ weight x * m²`.
- `Papers.arxiv_2103_09818.bbht_expected_queries_le`: BBHT Theorem 3 (`main.tex:591-593`),
  expected query complexity `≤ 136 * √(N / weight x)` (`O(√(N / t))`).
- `Papers.arxiv_2103_09818.sum_inv_sqrt_le` and `bbht_findAll_expected_queries_le`:
  Lemma 4.1 of Childs–Kothari 2012 (`main.tex:594-596`), `O(√(N * k))` expected queries to
  discover all `k` marked items.
- `Papers.arxiv_2103_09818.quantumFindAll_spec` and `quantumFindAll_spec_const_err`:
  Remark 2 (`\label{remark:monteCarlo}`, `main.tex:599-603`), Monte Carlo amplified discovery
  of all marked items with total error `≤ δ` and query complexity `O(√(N * k) ln (M / δ))`
  (in particular `O(√(N * M) ln M)` for constant error `δ = 1/3` and `M ≥ 2`).
-/

public section

namespace Papers.arxiv_2103_09818

open Finset Real Cslib.Quantum Cslib.BitString

/-! ### BBHT unknown-count single-scale lower bound -/

/-- For `1 ≤ t` with `4 * t ≤ 3 * N` and `c² * N ≤ t * m²`, the range `m` satisfies
`c ≤ m * sin (2 * searchAngle N t)`. Generalizes `Cslib.Quantum.le_mul_sin_two_mul_searchAngle`
to arbitrary marked weight `t ≤ 3N/4` (Boyer–Brassard–Høyer–Tapp 1998, Theorem 3). -/
theorem le_mul_sin_two_mul_searchAngle_of_weight {N t m : ℕ} {c : ℝ}
    (ht : 1 ≤ t) (htN : 4 * t ≤ 3 * N) (hc : 0 ≤ c) (hm : c ^ 2 * N ≤ t * m ^ 2) :
    c ≤ m * Real.sin (2 * searchAngle N t) := by
  have ht_lt : t < N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h4t : 4 * (t : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast htN
  rw [Real.sin_two_mul, sin_searchAngle ht_lt.le, cos_searchAngle]
  have h1 : (0 : ℝ) ≤ 1 - t / N := by rw [sub_nonneg, div_le_one hN0]; linarith
  have hab : Real.sqrt (t / N) ^ 2 * Real.sqrt (1 - t / N) ^ 2 = t * (N - t) / N ^ 2 := by
    rw [Real.sq_sqrt (div_nonneg (Nat.cast_nonneg t) hN0.le), Real.sq_sqrt h1]
    field_simp
  set a := Real.sqrt (t / N)
  set b := Real.sqrt (1 - t / N)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hkey : (t : ℝ) * (N : ℝ) ≤ 4 * (t : ℝ) * ((N : ℝ) - (t : ℝ)) := by nlinarith
  have hsq : c ^ 2 ≤ (m * (2 * a * b)) ^ 2 := by
    rw [show (m * (2 * a * b)) ^ 2 = m ^ 2 * (4 * (a ^ 2 * b ^ 2)) by ring, hab,
      show (m : ℝ) ^ 2 * (4 * (t * (N - t) / N ^ 2)) = m ^ 2 * (4 * t * (N - t)) / N ^ 2 by ring,
      le_div_iff₀ (by positivity)]
    calc c ^ 2 * (N : ℝ) ^ 2 = (c ^ 2 * N) * N := by ring
      _ ≤ (t * (m : ℝ) ^ 2) * N := by gcongr
      _ = (m : ℝ) ^ 2 * (t * N) := by ring
      _ ≤ (m : ℝ) ^ 2 * (4 * t * (N - t)) := by gcongr
  exact (pow_le_pow_iff_left₀ hc (by positivity) two_ne_zero).mp hsq

/-- **BBHT unknown-count success probability bound** (`main.tex:591-593`): if `1 ≤ weight x`,
`4 * weight x ≤ 3 * N`, `0 < c`, and `c² * N ≤ weight x * m²`, then `randomGrover N m`
measures a marked item with probability at least `1/2 - 1/(4c)` after `m - 1` queries. -/
theorem le_sum_regProb_run_randomGrover_of_weight {N m : ℕ} {c : ℝ} (hN : 0 < N)
    (hc : 0 < c) (x : Cslib.BitString N) (ht : 1 ≤ weight x) (htN : 4 * weight x ≤ 3 * N)
    (hm : c ^ 2 * N ≤ weight x * m ^ 2) :
    1 / 2 - 1 / (4 * c) ≤ ∑ i with x i = true,
      regProb (run (randomGrover N m) (randomGroverInit N m) x (m - 1)) i := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h ↦ by
    have hpos : (0 : ℝ) < c ^ 2 * N := mul_pos (pow_pos hc 2) (Nat.cast_pos.mpr hN)
    simp [h] at hm
    linarith
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  rw [sum_regProb_run_randomGrover hN (by omega), le_div_iff₀ hm']
  have hsin := le_mul_sin_two_mul_searchAngle_of_weight ht htN hc.le hm
  have hpos : 0 < Real.sin (2 * searchAngle N (weight x)) :=
    pos_of_mul_pos_right (hc.trans_le hsin) hm'.le
  have hle := le_sum_sin_sq (searchAngle N (weight x)) m hpos
  have h4 : 1 / (4 * Real.sin (2 * searchAngle N (weight x))) ≤ m / (4 * c) := by
    rw [div_le_div_iff₀ (mul_pos (by norm_num) hpos) (mul_pos (by norm_num) hc)]
    linarith
  have hring : (1 / 2 - 1 / (4 * c)) * m = m / 2 - m / (4 * c) := by ring
  linarith

/-- For `m = 1` (`0` Grover iterations + `1` check query), `randomGrover N 1` samples uniformly
and measures a marked item with exact probability `weight x / N`. -/
theorem sum_regProb_run_randomGrover_one {N : ℕ} (hN : 0 < N) (x : Cslib.BitString N) :
    ∑ i with x i = true,
      regProb (run (randomGrover N 1) (randomGroverInit N 1) x 0) i = (weight x : ℝ) / N := by
  rw [sum_regProb_run_randomGrover hN (by omega)]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, one_mul, Nat.cast_one,
    div_one]
  rw [sin_searchAngle (weight_le_length x), Real.sq_sqrt (by positivity)]

/-! ### Verified single-trial quantum search via `Cslib.Quantum.measure` -/

/-- The checked `m`-query quantum search state: `randomGrover N m` for `m - 1` queries followed
by `Cslib.Quantum.check` (`1` query verifying whether the measured index is marked). -/
noncomputable def groverCheckState (N m : ℕ) (x : Cslib.BitString N) :
    State N (Unit × Fin m) :=
  run (check (m - 1) (randomGrover N m)) (randomGroverInit N m) x m

theorem norm_groverCheckState {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (x : Cslib.BitString N) :
    ‖groverCheckState N m x‖ = 1 := by
  rw [groverCheckState, norm_run, norm_randomGroverInit hN hm]

/-- **Single verified `m`-query quantum search trial**: prepares `groverCheckState N m x`,
performs projective measurement `Cslib.Quantum.measure`, and outputs `some i` if the check bit
is `true`, or `none` otherwise. -/
noncomputable def quantumSearchTrial {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (x : Cslib.BitString N) : PMF (Option (Fin N)) :=
  (measure (groverCheckState N m x) (norm_groverCheckState hN hm x)).map
    fun p ↦ if p.2.1 then some p.1 else none

/-- Zero false positives for `quantumSearchTrial`: an unmarked index `i` (`x i = false`) is
returned with probability `0`. -/
theorem quantumSearchTrial_some_eq_zero {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (x : Cslib.BitString N) {i : Fin N} (hx : x i = false) :
    quantumSearchTrial hN hm x (some i) = 0 := by
  classical
  rw [quantumSearchTrial, PMF.map_apply, tsum_eq_zero_iff]
  intro ⟨j, b, w⟩
  cases b with
  | false => simp
  | true =>
    by_cases hji : i = j
    · subst hji
      simp only [↓reduceIte, measure_apply]
      have hamp : (groverCheckState N m x).ofLp (i, true, w) = 0 := by
        have hrun : groverCheckState N m x =
            run (check (m - 1) (randomGrover N m)) (randomGroverInit N m) x ((m - 1) + 1) := by
          rw [groverCheckState, Nat.sub_add_cancel hm]
        rw [hrun, run_check (fun i' w' ↦ run_randomGrover_ctrl hN (by omega) x i' w')]
        simp [hx]
      simp [hamp]
    · simp [hji]

/-- Exact failure probability of `quantumSearchTrial`: equals
`ENNReal.ofReal (1 - ∑ i with x i = true, regProb ...)`. -/
theorem quantumSearchTrial_none {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (x : Cslib.BitString N) :
    quantumSearchTrial hN hm x none =
      ENNReal.ofReal (1 - ∑ i with x i = true,
        regProb (run (randomGrover N m) (randomGroverInit N m) x (m - 1)) i) := by
  classical
  let ψ := groverCheckState N m x
  let hψ := norm_groverCheckState hN hm x
  let S : Finset (Fin N × Bool × (Unit × Fin m)) :=
    Finset.univ.filter fun p ↦ p.2.1 = true
  have hpre : quantumSearchTrial hN hm x none = ∑ p ∈ Sᶜ, measure ψ hψ p := by
    rw [quantumSearchTrial, PMF.map_apply, tsum_fintype]
    rw [show ∑ p ∈ Sᶜ, measure ψ hψ p = ∑ p, if p ∈ Sᶜ then measure ψ hψ p else 0 by
      rw [← Finset.sum_filter]; congr 1; ext p; simp]
    refine Finset.sum_congr rfl fun ⟨i, b, w⟩ _ ↦ ?_
    cases b <;> simp [S, ψ]
  have hsum_meas : ∑ p ∈ Sᶜ, measure ψ hψ p = ENNReal.ofReal (measureProb ψ Sᶜ) := by
    simp only [measure_apply, measureProb, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  have hcompl : measureProb ψ Sᶜ = 1 - measureProb ψ S := by
    rw [measureProb_compl, hψ, one_pow]
  have hcheck : measureProb ψ S =
      ∑ i with x i = true,
        regProb (run (randomGrover N m) (randomGroverInit N m) x (m - 1)) i := by
    have hm1 : m = (m - 1) + 1 := by omega
    have h := measureProb_run_check (T := m - 1) (U := randomGrover N m)
      (ψ₀ := randomGroverInit N m) (x := x)
      (fun i w ↦ run_randomGrover_ctrl hN (by omega) x i w)
    simpa [ψ, groverCheckState, ← hm1, S] using h
  rw [hpre, hsum_meas, hcompl, hcheck]

/-! ### Sequential trial composition and scale-`r` BBHT block -/

/-- Runs trial `p`, returning immediately if `p` finds an item (`some a`), else runs `q`. -/
noncomputable def orElseTrial {α : Type*} (p q : PMF (Option α)) : PMF (Option α) :=
  p.bind fun o ↦ match o with
    | some a => PMF.pure (some a)
    | none => q

theorem orElseTrial_none {α : Type*} (p q : PMF (Option α)) :
    orElseTrial p q none = p none * q none := by
  rw [orElseTrial, PMF.bind_apply, tsum_eq_single none]
  intro o ho
  cases o with
  | none => exact (ho rfl).elim
  | some a => simp

theorem orElseTrial_some_eq_zero {α : Type*} {p q : PMF (Option α)} {a : α}
    (hp : p (some a) = 0) (hq : q (some a) = 0) :
    orElseTrial p q (some a) = 0 := by
  rw [orElseTrial, PMF.bind_apply, tsum_eq_zero_iff]
  intro o
  cases o with
  | none => simp [hq]
  | some b =>
    by_cases hba : b = a
    · subst hba; simp [hp]
    · simp [PMF.pure_apply, Ne.symm hba]

/-- Scale-`r` quantum block: a `1`-query uniform check followed by two independent `2^r`-query
`randomGrover` check trials (`2 * 2^r + 1` total queries). -/
noncomputable def scaleTrial {N : ℕ} (hN : 0 < N) (r : ℕ) (x : Cslib.BitString N) :
    PMF (Option (Fin N)) :=
  orElseTrial
    (quantumSearchTrial hN Nat.one_pos x)
    (orElseTrial
      (quantumSearchTrial hN (Nat.two_pow_pos r) x)
      (quantumSearchTrial hN (Nat.two_pow_pos r) x))

/-- Exact query cost of one execution of `scaleTrial` at scale `r`. -/
@[expose] def scaleCost (r : ℕ) : ℕ := 1 + 2 * 2 ^ r

theorem scaleCost_le (r : ℕ) : scaleCost r ≤ 3 * 2 ^ r := by
  have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  dsimp [scaleCost]
  omega

/-- Zero false positives for `scaleTrial`. -/
theorem scaleTrial_some_eq_zero {N : ℕ} (hN : 0 < N) (r : ℕ) (x : Cslib.BitString N)
    {i : Fin N} (hx : x i = false) :
    scaleTrial hN r x (some i) = 0 :=
  orElseTrial_some_eq_zero
    (quantumSearchTrial_some_eq_zero hN Nat.one_pos x hx)
    (orElseTrial_some_eq_zero
      (quantumSearchTrial_some_eq_zero hN (Nat.two_pow_pos r) x hx)
      (quantumSearchTrial_some_eq_zero hN (Nat.two_pow_pos r) x hx))

/-- Target doubling scale `r*(N, t)` for `t` marked items among `N`:
`0` if `4 * t > 3 * N`, else `⌈log₂ (2 * (⌊√(N / t)⌋ + 1))⌉`. -/
def targetScale (N t : ℕ) : ℕ :=
  if 3 * N < 4 * t then 0 else Nat.clog 2 (2 * (Nat.sqrt (N / t) + 1))

/-- Maximum doubling scale `r_max(N) = ⌈log₂ (2 * (⌊√N⌋ + 1))⌉`. -/
def maxScale (N : ℕ) : ℕ :=
  Nat.clog 2 (2 * (Nat.sqrt N + 1))

theorem targetScale_le_maxScale (N t : ℕ) : targetScale N t ≤ maxScale N := by
  dsimp [targetScale, maxScale]
  split_ifs
  · exact Nat.zero_le _
  · refine Nat.clog_mono_right 2 ?_
    have hdiv : N / t ≤ N := Nat.div_le_self N t
    have hsq : Nat.sqrt (N / t) ≤ Nat.sqrt N := Nat.sqrt_le_sqrt hdiv
    omega

theorem two_pow_targetScale_le {N t : ℕ} (ht : 1 ≤ t) (htN : t ≤ N) :
    (2 ^ targetScale N t : ℝ) ≤ 8 * Real.sqrt ((N : ℝ) / (t : ℝ)) := by
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt ((N : ℝ) / (t : ℝ)) := by
    rw [Real.le_sqrt (by positivity) (by positivity), one_pow,
      le_div_iff₀ (Nat.cast_pos.mpr ht)]
    simpa using (Nat.cast_le (α := ℝ).mpr htN)
  dsimp [targetScale]
  split_ifs
  · simp only [pow_zero]
    linarith
  · set k := 2 * (Nat.sqrt (N / t) + 1)
    have hk1 : 1 < k := by omega
    have hpow_le : 2 ^ Nat.clog 2 k ≤ 2 * k := by
      have hpos : 0 < Nat.clog 2 k := Nat.clog_pos (by omega : 1 < 2) hk1
      have hlt : 2 ^ (Nat.clog 2 k - 1) < k := Nat.pow_pred_clog_lt_self 2 hk1
      have hpow : 2 ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k - 1) := by
        conv_lhs => rw [show Nat.clog 2 k = (Nat.clog 2 k - 1) + 1 by omega, pow_succ, Nat.mul_comm]
      omega
    have hsqrt_le : (Nat.sqrt (N / t) : ℝ) ≤ Real.sqrt ((N : ℝ) / (t : ℝ)) := by
      have h1 : ((Nat.sqrt (N / t) : ℕ) : ℝ) ^ 2 ≤ ((N / t : ℕ) : ℝ) := by
        rw [sq]
        exact_mod_cast Nat.sqrt_le (N / t)
      have h2 : ((N / t : ℕ) : ℝ) ≤ (N : ℝ) / (t : ℝ) := Nat.cast_div_le
      rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
      exact h1.trans h2
    have hcast : ((2 ^ Nat.clog 2 k : ℕ) : ℝ) ≤ 4 * ((Nat.sqrt (N / t) : ℝ) + 1) := by
      have h' : ((2 ^ Nat.clog 2 k : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast hpow_le
      push_cast [k] at h' ⊢
      linarith
    push_cast at hcast
    linarith

theorem two_pow_maxScale_le {N : ℕ} (hN : 1 ≤ N) :
    (2 ^ maxScale N : ℝ) ≤ 8 * Real.sqrt N := by
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by positivity) (by positivity), one_pow]
    exact_mod_cast hN
  dsimp [maxScale]
  set k := 2 * (Nat.sqrt N + 1)
  have hk1 : 1 < k := by omega
  have hpow_le : 2 ^ Nat.clog 2 k ≤ 2 * k := by
    have hpos : 0 < Nat.clog 2 k := Nat.clog_pos (by omega : 1 < 2) hk1
    have hlt : 2 ^ (Nat.clog 2 k - 1) < k := Nat.pow_pred_clog_lt_self 2 hk1
    have hpow : 2 ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k - 1) := by
      conv_lhs => rw [show Nat.clog 2 k = (Nat.clog 2 k - 1) + 1 by omega, pow_succ, Nat.mul_comm]
    omega
  have hcast : ((2 ^ Nat.clog 2 k : ℕ) : ℝ) ≤ 4 * ((Nat.sqrt N : ℝ) + 1) := by
    have h' : ((2 ^ Nat.clog 2 k : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast hpow_le
    push_cast [k] at h' ⊢
    linarith
  push_cast at hcast
  linarith [Real.nat_sqrt_le_real_sqrt (a := N)]

/-- **Core BBHT scale bound**: whenever `1 ≤ weight x` and `r ≥ targetScale N (weight x)`,
a single execution of `scaleTrial hN r x` fails with probability at most `25 / 64` (and hence
at most `1 / 2`). -/
theorem scaleTrial_none_le {N : ℕ} (hN : 0 < N) (x : Cslib.BitString N) (ht : 1 ≤ weight x)
    {r : ℕ} (hr : targetScale N (weight x) ≤ r) :
    scaleTrial hN r x none ≤ ENNReal.ofReal (25 / 64) := by
  rw [scaleTrial, orElseTrial_none, orElseTrial_none]
  by_cases hdense : 3 * N < 4 * weight x
  · have h1 : quantumSearchTrial hN Nat.one_pos x none ≤ ENNReal.ofReal (1 / 4) := by
      rw [quantumSearchTrial_none, sum_regProb_run_randomGrover_one hN x]
      refine ENNReal.ofReal_le_ofReal ?_
      have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hd : 3 * (N : ℝ) < 4 * (weight x : ℝ) := by exact_mod_cast hdense
      have : (3 / 4 : ℝ) < (weight x : ℝ) / N := by rw [div_lt_div_iff₀ (by norm_num) hN']; linarith
      linarith
    have hle1 : quantumSearchTrial hN (Nat.two_pow_pos r) x none ≤ 1 := PMF.coe_le_one _ _
    calc quantumSearchTrial hN Nat.one_pos x none *
          (quantumSearchTrial hN (Nat.two_pow_pos r) x none *
            quantumSearchTrial hN (Nat.two_pow_pos r) x none)
        ≤ ENNReal.ofReal (1 / 4) * (1 * 1) := by gcongr
      _ = ENNReal.ofReal (1 / 4) := by simp
      _ ≤ ENNReal.ofReal (25 / 64) := ENNReal.ofReal_le_ofReal (by norm_num)
  · have h4t : 4 * weight x ≤ 3 * N := by omega
    have htarget : targetScale N (weight x) =
        Nat.clog 2 (2 * (Nat.sqrt (N / weight x) + 1)) := by
      simp [targetScale, hdense]
    have hpow_ge : 2 * (Nat.sqrt (N / weight x) + 1) ≤ 2 ^ r := by
      calc 2 * (Nat.sqrt (N / weight x) + 1)
          ≤ 2 ^ Nat.clog 2 (2 * (Nat.sqrt (N / weight x) + 1)) := Nat.le_pow_clog (by omega) _
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (htarget ▸ hr)
    have hmul_cond : (2 : ℝ) ^ 2 * N ≤ weight x * ((2 ^ r : ℕ) : ℝ) ^ 2 := by
      have hnat : 4 * N ≤ weight x * (2 ^ r) ^ 2 := by
        have hlt1 : N < weight x * (N / weight x + 1) := Nat.lt_mul_div_succ N ht
        have hlt2 : N / weight x + 1 ≤ (Nat.sqrt (N / weight x) + 1) ^ 2 :=
          Nat.lt_succ_sqrt' (N / weight x)
        have hsq : 4 * (Nat.sqrt (N / weight x) + 1) ^ 2 ≤ (2 ^ r) ^ 2 := by
          have : (2 * (Nat.sqrt (N / weight x) + 1)) ^ 2 ≤ (2 ^ r) ^ 2 :=
            Nat.pow_le_pow_left hpow_ge 2
          nlinarith
        calc 4 * N ≤ 4 * (weight x * (N / weight x + 1)) := by omega
          _ = weight x * (4 * (N / weight x + 1)) := by ring
          _ ≤ weight x * (4 * (Nat.sqrt (N / weight x) + 1) ^ 2) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 hlt2)
          _ ≤ weight x * (2 ^ r) ^ 2 := Nat.mul_le_mul_left _ hsq
      have hcast : ((4 * N : ℕ) : ℝ) ≤ ((weight x * (2 ^ r) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast ⊢
      linarith
    have hprob := le_sum_regProb_run_randomGrover_of_weight hN (m := 2 ^ r) (c := 2)
      (by norm_num) x ht h4t hmul_cond
    have hfail : quantumSearchTrial hN (Nat.two_pow_pos r) x none ≤ ENNReal.ofReal (5 / 8) := by
      rw [quantumSearchTrial_none]
      refine ENNReal.ofReal_le_ofReal ?_
      linarith
    have h1 : quantumSearchTrial hN Nat.one_pos x none ≤ 1 := PMF.coe_le_one _ _
    calc quantumSearchTrial hN Nat.one_pos x none *
          (quantumSearchTrial hN (Nat.two_pow_pos r) x none *
            quantumSearchTrial hN (Nat.two_pow_pos r) x none)
        ≤ 1 * (ENNReal.ofReal (5 / 8) * ENNReal.ofReal (5 / 8)) := by gcongr
      _ = ENNReal.ofReal (5 / 8 * (5 / 8)) := by
            rw [one_mul, ← ENNReal.ofReal_mul (by norm_num)]
      _ = ENNReal.ofReal (25 / 64) := by norm_num

/-! ### BBHT Theorem 3 (`O(√(N / t))`) and CK12 Lemma 4.1 (`O(√(N * k))`) -/

/-- Probability that the unamplified doubling-schedule BBHT algorithm has not yet found a
marked item before entering scale `r`. -/
noncomputable def bbhtReachProb {N : ℕ} (hN : 0 < N) (x : Cslib.BitString N) (r : ℕ) : ℝ :=
  ∏ s ∈ Finset.range r, (scaleTrial hN s x none).toReal

/-- Expected query complexity of the doubling-schedule BBHT algorithm on input `x`. -/
noncomputable def bbhtExpectedQueries {N : ℕ} (hN : 0 < N) (x : Cslib.BitString N) : ℝ :=
  ∑' r : ℕ, bbhtReachProb hN x r * (scaleCost r : ℝ)

private theorem bbhtReachProb_le_one {N : ℕ} (hN : 0 < N) (x : Cslib.BitString N) (r : ℕ) :
    bbhtReachProb hN x r ≤ 1 := by
  induction r with
  | zero => simp [bbhtReachProb]
  | succ r ih =>
    rw [bbhtReachProb, Finset.prod_range_succ]
    have hle : scaleTrial hN r x none ≤ 1 := PMF.coe_le_one _ _
    have hstep : (scaleTrial hN r x none).toReal ≤ 1 :=
      (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle)
        ENNReal.one_ne_top).mpr hle
    calc bbhtReachProb hN x r * (scaleTrial hN r x none).toReal
        ≤ 1 * 1 := mul_le_mul ih hstep ENNReal.toReal_nonneg zero_le_one
      _ = 1 := one_mul 1

private theorem bbhtReachProb_nonneg {N : ℕ} (hN : 0 < N) (x : Cslib.BitString N) (r : ℕ) :
    0 ≤ bbhtReachProb hN x r :=
  Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

private theorem bbhtReachProb_add_le {N : ℕ} (hN : 0 < N) (x : Cslib.BitString N)
    (ht : 1 ≤ weight x) (s : ℕ) :
    bbhtReachProb hN x (targetScale N (weight x) + s) ≤ (25 / 64 : ℝ) ^ s := by
  induction s with
  | zero =>
    simp only [Nat.add_zero, pow_zero]
    exact bbhtReachProb_le_one hN x _
  | succ s ih =>
    rw [bbhtReachProb, show targetScale N (weight x) + (s + 1) =
        (targetScale N (weight x) + s) + 1 by omega, Finset.prod_range_succ, pow_succ]
    have hstep : (scaleTrial hN (targetScale N (weight x) + s) x none).toReal ≤ 25 / 64 := by
      have h := scaleTrial_none_le hN x ht (Nat.le_add_right _ s)
      have hne : scaleTrial hN (targetScale N (weight x) + s) x none ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
      simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 25 / 64)] using
        (ENNReal.toReal_le_toReal hne ENNReal.ofReal_ne_top).mpr h
    exact mul_le_mul ih hstep ENNReal.toReal_nonneg (by positivity)

/-- **BBHT Theorem 3** (`main.tex:591-593`, Boyer–Brassard–Høyer–Tapp 1998):
for any `x : BitString N` with `t = weight x ≥ 1`, the expected query complexity of the
doubling-schedule quantum search is at most `136 * √(N / t)` (`O(√(N / t))`). -/
theorem bbht_expected_queries_le {N : ℕ} (hN : 0 < N) (x : Cslib.BitString N)
    (ht : 1 ≤ weight x) :
    bbhtExpectedQueries hN x ≤ 136 * Real.sqrt ((N : ℝ) / (weight x : ℝ)) := by
  set r₀ := targetScale N (weight x)
  have hterm_tail : ∀ s : ℕ,
      bbhtReachProb hN x (r₀ + s) * (scaleCost (r₀ + s) : ℝ) ≤
        (3 * (2 : ℝ) ^ r₀) * (25 / 32 : ℝ) ^ s := by
    intro s
    have hcost : (scaleCost (r₀ + s) : ℝ) ≤ 3 * (2 : ℝ) ^ r₀ * (2 : ℝ) ^ s := by
      have hc : (scaleCost (r₀ + s) : ℝ) ≤ ((3 * 2 ^ (r₀ + s) : ℕ) : ℝ) := by
        exact_mod_cast scaleCost_le (r₀ + s)
      push_cast [pow_add] at hc ⊢
      linarith
    have hreach := bbhtReachProb_add_le hN x ht s
    calc bbhtReachProb hN x (r₀ + s) * (scaleCost (r₀ + s) : ℝ)
        ≤ (25 / 64 : ℝ) ^ s * (3 * (2 : ℝ) ^ r₀ * (2 : ℝ) ^ s) :=
            mul_le_mul hreach hcost (Nat.cast_nonneg _) (by positivity)
      _ = (3 * (2 : ℝ) ^ r₀) * ((25 / 64 : ℝ) * 2) ^ s := by rw [mul_pow]; ring
      _ = (3 * (2 : ℝ) ^ r₀) * (25 / 32 : ℝ) ^ s := by norm_num
  have hgeom_summable : Summable fun s : ℕ ↦ (3 * (2 : ℝ) ^ r₀) * (25 / 32 : ℝ) ^ s :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htail_summable : Summable fun s : ℕ ↦
      bbhtReachProb hN x (r₀ + s) * (scaleCost (r₀ + s) : ℝ) :=
    Summable.of_nonneg_of_le
      (fun s ↦ mul_nonneg (bbhtReachProb_nonneg hN x _) (Nat.cast_nonneg _))
      hterm_tail hgeom_summable
  have hfull_summable : Summable fun r : ℕ ↦ bbhtReachProb hN x r * (scaleCost r : ℝ) := by
    rw [← summable_nat_add_iff r₀]
    simpa only [Nat.add_comm] using htail_summable
  rw [bbhtExpectedQueries, ← hfull_summable.sum_add_tsum_nat_add r₀]
  have hhead : ∑ r ∈ Finset.range r₀, bbhtReachProb hN x r * (scaleCost r : ℝ) ≤
      3 * (2 : ℝ) ^ r₀ := by
    calc ∑ r ∈ Finset.range r₀, bbhtReachProb hN x r * (scaleCost r : ℝ)
        ≤ ∑ r ∈ Finset.range r₀, (1 : ℝ) * (3 * (2 : ℝ) ^ r) := by
            refine Finset.sum_le_sum fun r _ ↦ mul_le_mul (bbhtReachProb_le_one hN x r) ?_
              (Nat.cast_nonneg _) zero_le_one
            exact_mod_cast scaleCost_le r
      _ = 3 * ∑ r ∈ Finset.range r₀, (2 : ℝ) ^ r := by simp [Finset.mul_sum]
      _ = 3 * ((2 : ℝ) ^ r₀ - 1) := by rw [geom_sum_eq (by norm_num)]; ring
      _ ≤ 3 * (2 : ℝ) ^ r₀ := by linarith
  have htail : ∑' s : ℕ, bbhtReachProb hN x (s + r₀) * (scaleCost (s + r₀) : ℝ) ≤
      (96 / 7 : ℝ) * (2 : ℝ) ^ r₀ := by
    have hcomm : (fun s : ℕ ↦ bbhtReachProb hN x (s + r₀) * (scaleCost (s + r₀) : ℝ)) =
        fun s : ℕ ↦ bbhtReachProb hN x (r₀ + s) * (scaleCost (r₀ + s) : ℝ) := by
      funext s; rw [Nat.add_comm]
    rw [hcomm]
    calc ∑' s : ℕ, bbhtReachProb hN x (r₀ + s) * (scaleCost (r₀ + s) : ℝ)
        ≤ ∑' s : ℕ, (3 * (2 : ℝ) ^ r₀) * (25 / 32 : ℝ) ^ s :=
            htail_summable.tsum_le_tsum hterm_tail hgeom_summable
      _ = (3 * (2 : ℝ) ^ r₀) * (1 - 25 / 32 : ℝ)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = (96 / 7 : ℝ) * (2 : ℝ) ^ r₀ := by ring
  have hpow : (2 : ℝ) ^ r₀ ≤ 8 * Real.sqrt ((N : ℝ) / (weight x : ℝ)) :=
    two_pow_targetScale_le ht (weight_le_length x)
  have hsq : 0 ≤ Real.sqrt ((N : ℝ) / (weight x : ℝ)) := Real.sqrt_nonneg _
  linarith

/-- Elementary harmonic-square-root bound: `∑_{j=1}^k 1 / √j ≤ 2 * √k` (`main.tex:594-596`,
Childs–Kothari 2012, Lemma 4.1). -/
theorem sum_inv_sqrt_le (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (Real.sqrt (j : ℝ))⁻¹ ≤ 2 * Real.sqrt (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep : (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ + 2 * Real.sqrt (k : ℝ) ≤
        2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      have hk1 : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))
      have hsq_k : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
      have hsq_k1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; rfl
      have hle : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
      rw [← sub_nonneg]
      have hmul : 0 ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) *
          (2 * Real.sqrt ((k + 1 : ℕ) : ℝ) -
            ((Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ + 2 * Real.sqrt (k : ℝ))) := by
        have hinv : Real.sqrt ((k + 1 : ℕ) : ℝ) * (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ = 1 :=
          mul_inv_cancel₀ hk1.ne'
        have hdiff : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
            (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
          nlinarith [hsq_k, hsq_k1]
        have h2 : 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) *
            (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) ≥ 1 := by
          nlinarith [hle, hdiff]
        linarith [show Real.sqrt ((k + 1 : ℕ) : ℝ) *
            (2 * Real.sqrt ((k + 1 : ℕ) : ℝ) -
              ((Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ + 2 * Real.sqrt (k : ℝ))) =
            2 * Real.sqrt ((k + 1 : ℕ) : ℝ) *
              (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) -
            Real.sqrt ((k + 1 : ℕ) : ℝ) * (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ by ring]
      exact nonneg_of_mul_nonneg_right hmul hk1
    linarith

/-- **Childs–Kothari 2012, Lemma 4.1** (`main.tex:594-596`): summing BBHT's `O(√(N / j))`
expected query cost over `j = 1, ..., k` remaining marked items gives `≤ 272 * √(N * k)`
(`O(√(N * k))`) expected queries to discover all `k` marked items. -/
theorem bbht_findAll_expected_queries_le (N k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (136 : ℝ) * Real.sqrt ((N : ℝ) / (j : ℝ)) ≤
      272 * Real.sqrt ((N : ℝ) * (k : ℝ)) := by
  have hrewrite :
      ∑ j ∈ Finset.Icc 1 k, (136 : ℝ) * Real.sqrt ((N : ℝ) / (j : ℝ)) =
        136 * Real.sqrt (N : ℝ) * ∑ j ∈ Finset.Icc 1 k, (Real.sqrt (j : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.sqrt_div (Nat.cast_nonneg N), div_eq_mul_inv]
    ring
  rw [hrewrite, Real.sqrt_mul (Nat.cast_nonneg N)]
  have hsum := sum_inv_sqrt_le k
  have hsqrt : (0 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  nlinarith

/-! ### Monte Carlo amplified search and all-item discovery (`Remark 2`) -/

/-- Probability mass of a predicate `P` under a `PMF μ`, expressed as an `ENNReal` sum. -/
noncomputable def pmfProb {α : Type*} (μ : PMF α) (P : α → Prop) : ENNReal :=
  ∑' a, Set.indicator {x | P x} (fun x ↦ μ x) a

private theorem pmfProb_eq_tsum {α : Type*} (μ : PMF α) (P : α → Prop) [DecidablePred P] :
    pmfProb μ P = ∑' a, if P a then μ a else 0 := by
  rw [pmfProb]
  exact tsum_congr fun a ↦ by simp [Set.indicator]

theorem pmfProb_pure_of_true {α : Type*} {a : α} {P : α → Prop} (h : P a) :
    pmfProb (PMF.pure a) P = 1 := by
  classical
  rw [pmfProb_eq_tsum, tsum_eq_single a]
  · simp [h]
  · intro b hb; split_ifs <;> simp [PMF.pure_apply, hb]

theorem pmfProb_mono {α : Type*} (μ : PMF α) {P Q : α → Prop}
    (h : ∀ a, P a → Q a) :
    pmfProb μ P ≤ pmfProb μ Q := by
  classical
  rw [pmfProb_eq_tsum, pmfProb_eq_tsum]
  refine CompleteLattice.summable.tsum_le_tsum (fun a ↦ ?_) CompleteLattice.summable
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 (h a h1)).elim
  · exact bot_le
  · exact le_rfl

theorem pmfProb_map {α β : Type*} (μ : PMF α) (g : α → β) (P : β → Prop) :
    pmfProb (μ.map g) P = pmfProb μ (fun a ↦ P (g a)) := by
  classical
  rw [pmfProb_eq_tsum, pmfProb_eq_tsum]
  simp_rw [PMF.map_apply]
  calc (∑' b, if P b then ∑' a, if b = g a then μ a else 0 else 0)
      = ∑' b, ∑' a, if P b then (if b = g a then μ a else 0) else 0 :=
          tsum_congr fun b ↦ by split_ifs <;> simp
    _ = ∑' a, ∑' b, if P b then (if b = g a then μ a else 0) else 0 :=
          Summable.tsum_comm' CompleteLattice.summable (fun _ ↦ CompleteLattice.summable)
            (fun _ ↦ CompleteLattice.summable)
    _ = ∑' a, if P (g a) then μ a else 0 := by
          refine tsum_congr fun a ↦ ?_
          rw [tsum_eq_single (g a)]
          · simp
          · intro b hb; split_ifs <;> simp

theorem pmfProb_bind {α β : Type*} (μ : PMF α) (f : α → PMF β) (Q : β → Prop) :
    pmfProb (μ.bind f) Q = ∑' a, μ a * pmfProb (f a) Q := by
  classical
  rw [pmfProb_eq_tsum]
  simp_rw [PMF.bind_apply, pmfProb_eq_tsum]
  calc (∑' b, if Q b then ∑' a, μ a * f a b else 0)
      = ∑' b, ∑' a, if Q b then μ a * f a b else 0 :=
          tsum_congr fun b ↦ by split_ifs <;> simp
    _ = ∑' a, ∑' b, if Q b then μ a * f a b else 0 :=
          Summable.tsum_comm' CompleteLattice.summable (fun _ ↦ CompleteLattice.summable)
            (fun _ ↦ CompleteLattice.summable)
    _ = ∑' a, μ a * ∑' b, if Q b then f a b else 0 := by
          refine tsum_congr fun a ↦ ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun b ↦ by split_ifs <;> simp

private theorem pmfProb_add_compl {α : Type*} (μ : PMF α) (P : α → Prop) :
    pmfProb μ P + pmfProb μ (fun a ↦ ¬ P a) = 1 := by
  classical
  rw [pmfProb_eq_tsum, pmfProb_eq_tsum,
    ← CompleteLattice.summable.tsum_add CompleteLattice.summable]
  trans (∑' a, μ a)
  · exact tsum_congr fun a ↦ by by_cases h : P a <;> simp [h]
  · exact μ.tsum_coe

theorem pmfProb_bind_ge {α β : Type*} (μ : PMF α) (f : α → PMF β)
    (P : α → Prop) (Q : β → Prop) {p q : ENNReal}
    (hp : p ≤ pmfProb μ P) (hq : ∀ a, P a → q ≤ pmfProb (f a) Q) :
    p * q ≤ pmfProb (μ.bind f) Q := by
  classical
  rw [pmfProb_bind]
  calc p * q ≤ pmfProb μ P * q := by gcongr
    _ = (∑' a, if P a then μ a else 0) * q := by rw [pmfProb_eq_tsum]
    _ = ∑' a, (if P a then μ a else 0) * q := ENNReal.tsum_mul_right.symm
    _ ≤ ∑' a, μ a * pmfProb (f a) Q := by
          refine CompleteLattice.summable.tsum_le_tsum (fun a ↦ ?_) CompleteLattice.summable
          split_ifs with hPa
          · exact mul_le_mul_right (hq a hPa) (μ a)
          · simp

private theorem pmfProb_ge_of_fail_le {α : Type*} (μ : PMF α) (P : α → Prop)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hfail : pmfProb μ (fun a ↦ ¬ P a) ≤ ENNReal.ofReal ε) :
    ENNReal.ofReal (1 - ε) ≤ pmfProb μ P := by
  have hsum := pmfProb_add_compl μ P
  by_cases hε1 : 1 ≤ ε
  · have : 1 - ε ≤ 0 := by linarith
    rw [ENNReal.ofReal_eq_zero.mpr this]
    exact bot_le
  · have h1 : ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε = 1 := by
      rw [← ENNReal.ofReal_add (by linarith) hε0, sub_add_cancel, ENNReal.ofReal_one]
    have hadd : ENNReal.ofReal (1 - ε) + pmfProb μ (fun a ↦ ¬ P a) ≤
        pmfProb μ P + pmfProb μ (fun a ↦ ¬ P a) := by
      rw [hsum, ← h1]
      gcongr
    have hne : pmfProb μ (fun a ↦ ¬ P a) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfail
    exact (ENNReal.add_le_add_iff_right hne).mp hadd

/-- Runs up to `R` independent repetitions of `scaleTrial hN r x`, stopping upon finding a
marked item, and recording the exact number of queries used. -/
noncomputable def ampScaleTrial {N : ℕ} (hN : 0 < N) (r : ℕ) :
    ℕ → Cslib.BitString N → PMF (Option (Fin N) × ℕ)
  | 0, _ => PMF.pure (none, 0)
  | R + 1, x =>
    (scaleTrial hN r x).bind fun o ↦
      match o with
      | some i => PMF.pure (some i, scaleCost r)
      | none => (ampScaleTrial hN r R x).map fun p ↦ (p.1, scaleCost r + p.2)

private theorem ampScaleTrial_support {N : ℕ} (hN : 0 < N) (r R : ℕ) (x : Cslib.BitString N) :
    ∀ p : Option (Fin N) × ℕ, p ∈ (ampScaleTrial hN r R x).support →
      (∀ i, p.1 = some i → x i = true) ∧ p.2 ≤ R * scaleCost r := by
  induction R with
  | zero =>
    intro ⟨o, q⟩ h
    simp only [ampScaleTrial, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨?_, by simp⟩
    intro _ h'; cases h'
  | succ R ih =>
    intro ⟨o, q⟩ h
    rw [ampScaleTrial, PMF.mem_support_bind_iff] at h
    rcases h with ⟨o', ho'1, ho'2⟩
    cases o' with
    | some i =>
      simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at ho'2
      rcases ho'2 with ⟨rfl, rfl⟩
      refine ⟨fun i' hi' ↦ ?_, ?_⟩
      · cases hi'
        by_contra hf
        exact (Function.mem_support.mp ho'1)
          (scaleTrial_some_eq_zero hN r x (Bool.eq_false_iff.mpr hf))
      · calc scaleCost r = 1 * scaleCost r := (one_mul _).symm
          _ ≤ (R + 1) * scaleCost r := Nat.mul_le_mul_right _ (Nat.succ_pos R)
    | none =>
      rw [PMF.mem_support_map_iff] at ho'2
      rcases ho'2 with ⟨⟨o₁, q₁⟩, hp'1, hp'2⟩
      rcases Prod.mk.inj hp'2 with ⟨rfl, rfl⟩
      rcases ih (o₁, q₁) hp'1 with ⟨hvalid, hqle⟩
      exact ⟨hvalid, by rw [Nat.succ_mul, Nat.add_comm]; omega⟩

private theorem ampScaleTrial_fail_prob {N : ℕ} (hN : 0 < N) (r R : ℕ) (x : Cslib.BitString N) :
    pmfProb (ampScaleTrial hN r R x) (fun p ↦ p.1 = none) = (scaleTrial hN r x none) ^ R := by
  classical
  induction R with
  | zero =>
    rw [pow_zero, pmfProb_eq_tsum, ampScaleTrial, tsum_eq_single (none, 0)]
    · simp
    · intro ⟨o, q⟩ hne
      split_ifs with h
      · simp [PMF.pure_apply, hne]
      · rfl
  | succ R ih =>
    rw [pow_succ', ampScaleTrial, pmfProb_bind, tsum_eq_single none]
    · rw [pmfProb_map, ← ih]
    · intro o ho
      cases o with
      | none => exact (ho rfl).elim
      | some i =>
        have hzero : pmfProb (PMF.pure (some i, scaleCost r)) (fun p ↦ p.1 = none) = 0 := by
          rw [pmfProb_eq_tsum, tsum_eq_zero_iff]
          intro ⟨o', q'⟩
          split_ifs with h
          · subst h; simp
          · rfl
        rw [hzero, mul_zero]

/-- Runs `ampScaleTrial hN r R x` sequentially for scales `r = 0, 1, ..., limit`, stopping at
the first scale that finds a marked item and accumulating exact queries. -/
noncomputable def ampDoublingUpTo {N : ℕ} (hN : 0 < N) (R : ℕ) :
    ℕ → Cslib.BitString N → PMF (Option (Fin N) × ℕ)
  | 0, x => ampScaleTrial hN 0 R x
  | limit + 1, x =>
    (ampDoublingUpTo hN R limit x).bind fun p ↦
      match p.1 with
      | some i => PMF.pure (some i, p.2)
      | none => (ampScaleTrial hN (limit + 1) R x).map fun q ↦ (q.1, p.2 + q.2)

/-- **Monte Carlo amplified `GroverSearch`** (`main.tex:599-603`): runs `ampDoublingUpTo` up
to `maxScale N`. -/
noncomputable def ampGroverSearch {N : ℕ} (hN : 0 < N) (R : ℕ) (x : Cslib.BitString N) :
    PMF (Option (Fin N) × ℕ) :=
  ampDoublingUpTo hN R (maxScale N) x

private theorem sum_scaleCost_le (limit : ℕ) :
    ∑ r ∈ Finset.range (limit + 1), scaleCost r ≤ 6 * 2 ^ limit := by
  induction limit with
  | zero => simp [scaleCost]
  | succ limit ih =>
    rw [Finset.sum_range_succ]
    have hc := scaleCost_le (limit + 1)
    have hpow : 2 ^ (limit + 1) = 2 * 2 ^ limit := by rw [pow_succ, Nat.mul_comm]
    omega

private theorem ampDoublingUpTo_support {N : ℕ} (hN : 0 < N) (R limit : ℕ)
    (x : Cslib.BitString N) :
    ∀ p : Option (Fin N) × ℕ, p ∈ (ampDoublingUpTo hN R limit x).support →
      (∀ i, p.1 = some i → x i = true) ∧
      p.2 ≤ R * ∑ r ∈ Finset.range (limit + 1), scaleCost r := by
  induction limit with
  | zero =>
    intro p hp
    simpa [ampDoublingUpTo, Finset.sum_range_one] using ampScaleTrial_support hN 0 R x p hp
  | succ limit ih =>
    intro ⟨o, q⟩ h
    rw [ampDoublingUpTo, PMF.mem_support_bind_iff] at h
    rcases h with ⟨⟨o₁, q₁⟩, h1, h2⟩
    rcases ih (o₁, q₁) h1 with ⟨hv1, hq1⟩
    cases o₁ with
    | some i =>
      simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at h2
      rcases h2 with ⟨rfl, rfl⟩
      refine ⟨hv1, hq1.trans (Nat.mul_le_mul_left R ?_)⟩
      conv_rhs => rw [Finset.sum_range_succ]
      exact Nat.le_add_right _ _
    | none =>
      rw [PMF.mem_support_map_iff] at h2
      rcases h2 with ⟨⟨o₂, q₂⟩, hp2, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      rcases ampScaleTrial_support hN (limit + 1) R x (o₂, q₂) hp2 with ⟨hv2, hq2⟩
      refine ⟨hv2, ?_⟩
      rw [Finset.sum_range_succ, Nat.mul_add]
      exact Nat.add_le_add hq1 hq2

private theorem ampDoublingUpTo_fail_prob {N : ℕ} (hN : 0 < N) (R limit : ℕ)
    (x : Cslib.BitString N) :
    pmfProb (ampDoublingUpTo hN R limit x) (fun p ↦ p.1 = none) =
      ∏ r ∈ Finset.range (limit + 1), (scaleTrial hN r x none) ^ R := by
  classical
  induction limit with
  | zero =>
    simpa [ampDoublingUpTo, Finset.prod_range_one] using ampScaleTrial_fail_prob hN 0 R x
  | succ limit ih =>
    rw [Finset.prod_range_succ, ← ih, ampDoublingUpTo, pmfProb_bind]
    have hterm :
        (fun p₁ : Option (Fin N) × ℕ ↦
          ampDoublingUpTo hN R limit x p₁ *
            pmfProb (match p₁.1 with
              | some i => PMF.pure (some i, p₁.2)
              | none => (ampScaleTrial hN (limit + 1) R x).map fun q ↦ (q.1, p₁.2 + q.2))
              (fun p ↦ p.1 = none)) =
        fun p₁ ↦
          (if p₁.1 = none then ampDoublingUpTo hN R limit x p₁ else 0) *
            (scaleTrial hN (limit + 1) x none) ^ R := by
      funext ⟨o₁, q₁⟩
      cases o₁ with
      | some i =>
        have hzero : pmfProb (PMF.pure (some i, q₁)) (fun p ↦ p.1 = none) = 0 := by
          rw [pmfProb_eq_tsum, tsum_eq_zero_iff]
          intro ⟨o, q⟩; split_ifs with h
          · subst h; simp
          · rfl
        simp [hzero]
      | none =>
        simp only [↓reduceIte]
        rw [pmfProb_map, ampScaleTrial_fail_prob]
    rw [hterm, ENNReal.tsum_mul_right, pmfProb_eq_tsum]

private theorem ampDoublingUpTo_mono_success {N : ℕ} (hN : 0 < N) (R : ℕ)
    {k limit : ℕ} (hkl : k ≤ limit) (x : Cslib.BitString N) (B : ℕ) :
    pmfProb (ampDoublingUpTo hN R k x) (fun p ↦ p.1.isSome ∧ p.2 ≤ B) ≤
      pmfProb (ampDoublingUpTo hN R limit x) (fun p ↦ p.1.isSome ∧ p.2 ≤ B) := by
  classical
  induction limit with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; exact le_rfl
  | succ limit ih =>
    rcases eq_or_lt_of_le hkl with rfl | hlt
    · exact le_rfl
    · refine (ih (by omega)).trans ?_
      have hstep :
          pmfProb (ampDoublingUpTo hN R limit x) (fun p ↦ p.1.isSome ∧ p.2 ≤ B) * 1 ≤
            pmfProb (ampDoublingUpTo hN R (limit + 1) x) (fun p ↦ p.1.isSome ∧ p.2 ≤ B) := by
        rw [ampDoublingUpTo]
        refine pmfProb_bind_ge _ _ (fun p ↦ p.1.isSome ∧ p.2 ≤ B) _ le_rfl ?_
        rintro ⟨o, q⟩ ⟨hsome, hqB⟩
        cases o with
        | none => simp at hsome
        | some i =>
          rw [pmfProb_eq_tsum, tsum_eq_single (some i, q)]
          · simp [hqB]
          · intro p hp; split_ifs <;> simp [PMF.pure_apply, hp]
      simpa using hstep

/-- **Single-call specification of `ampGroverSearch`**:
1. Zero false positives: every `some i` returned satisfies `x i = true`.
2. If `weight x = 0`, returns `none` with probability `1` and `≤ 48 * R * √N` queries.
3. If `weight x = t ≥ 1`, returns `(some i, q)` with `x i = true` and
   `q ≤ 48 * R * √(N / t)` with probability at least `1 - (1 / 2) ^ R`. -/
theorem ampGroverSearch_spec {N : ℕ} (hN : 0 < N) (R : ℕ) (x : Cslib.BitString N) :
    (∀ p, p ∈ (ampGroverSearch hN R x).support →
      (∀ i, p.1 = some i → x i = true) ∧ (p.2 : ℝ) ≤ 48 * (R : ℝ) * Real.sqrt N) ∧
    (weight x = 0 →
      pmfProb (ampGroverSearch hN R x)
        (fun p ↦ p.1 = none ∧ (p.2 : ℝ) ≤ 48 * (R : ℝ) * Real.sqrt N) = 1) ∧
    (1 ≤ weight x →
      ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ R) ≤
        pmfProb (ampGroverSearch hN R x)
          (fun p ↦ (∃ i, p.1 = some i ∧ x i = true) ∧
            (p.2 : ℝ) ≤ 48 * (R : ℝ) * Real.sqrt ((N : ℝ) / (weight x : ℝ)))) := by
  classical
  have hsup : ∀ p, p ∈ (ampGroverSearch hN R x).support →
      (∀ i, p.1 = some i → x i = true) ∧ (p.2 : ℝ) ≤ 48 * (R : ℝ) * Real.sqrt N := by
    intro p hp
    rcases ampDoublingUpTo_support hN R (maxScale N) x p hp with ⟨hv, hq⟩
    refine ⟨hv, ?_⟩
    have h1 : p.2 ≤ R * (6 * 2 ^ maxScale N) :=
      hq.trans (Nat.mul_le_mul_left R (sum_scaleCost_le (maxScale N)))
    have hcast : (p.2 : ℝ) ≤ (R : ℝ) * (6 * (2 ^ maxScale N : ℝ)) := by exact_mod_cast h1
    have hpow := two_pow_maxScale_le hN
    nlinarith [Nat.cast_nonneg (α := ℝ) R]
  refine ⟨hsup, ?_, ?_⟩
  · intro hw0
    rw [pmfProb_eq_tsum]
    trans (∑' p, ampGroverSearch hN R x p)
    · refine tsum_congr fun p ↦ ?_
      by_cases hp : ampGroverSearch hN R x p = 0
      · simp [hp]
      · rcases hsup p (Function.mem_support.mpr hp) with ⟨hv, hq⟩
        have hnone : p.1 = none := by
          cases ho : p.1 with
          | none => rfl
          | some i =>
            have hxi : x i = true := hv i ho
            have hpos : 1 ≤ weight x := by
              rw [← card_activeInputs]
              exact Finset.card_pos.mpr ⟨i, (mem_activeInputs x i).mpr hxi⟩
            omega
        simp [hnone, hq]
    · exact (ampGroverSearch hN R x).tsum_coe
  · intro ht
    set r₀ := targetScale N (weight x)
    set B := R * ∑ r ∈ Finset.range (r₀ + 1), scaleCost r
    have hB_le : (B : ℝ) ≤ 48 * (R : ℝ) * Real.sqrt ((N : ℝ) / (weight x : ℝ)) := by
      have h1 : B ≤ R * (6 * 2 ^ r₀) := Nat.mul_le_mul_left R (sum_scaleCost_le r₀)
      have hcast : (B : ℝ) ≤ (R : ℝ) * (6 * (2 ^ r₀ : ℝ)) := by exact_mod_cast h1
      have hpow : (2 : ℝ) ^ r₀ ≤ 8 * Real.sqrt ((N : ℝ) / (weight x : ℝ)) :=
        two_pow_targetScale_le ht (weight_le_length x)
      nlinarith [Nat.cast_nonneg (α := ℝ) R]
    have hfail_r₀ : pmfProb (ampDoublingUpTo hN R r₀ x) (fun p ↦ p.1 = none) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ R) := by
      rw [ampDoublingUpTo_fail_prob, Finset.prod_range_succ]
      have hprod_le : ∏ r ∈ Finset.range r₀, (scaleTrial hN r x none) ^ R ≤ 1 :=
        Finset.prod_le_one fun r _ ↦ pow_le_one' (PMF.coe_le_one _ _) R
      have hlast : (scaleTrial hN r₀ x none) ^ R ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ R) := by
        calc (scaleTrial hN r₀ x none) ^ R
            ≤ (ENNReal.ofReal (25 / 64)) ^ R :=
                pow_le_pow_left' (scaleTrial_none_le hN x ht le_rfl) R
          _ ≤ (ENNReal.ofReal (1 / 2)) ^ R :=
                pow_le_pow_left' (ENNReal.ofReal_le_ofReal (by norm_num)) R
          _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ R) :=
                (ENNReal.ofReal_pow (by norm_num) R).symm
      calc _ ≤ 1 * ENNReal.ofReal ((1 / 2 : ℝ) ^ R) := mul_le_mul' hprod_le hlast
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ R) := one_mul _
    have hsucc_r₀ : ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ R) ≤
        pmfProb (ampDoublingUpTo hN R r₀ x) (fun p ↦ p.1.isSome ∧ p.2 ≤ B) := by
      have hcompl :
          pmfProb (ampDoublingUpTo hN R r₀ x) (fun p ↦ ¬ (p.1.isSome ∧ p.2 ≤ B)) ≤
            ENNReal.ofReal ((1 / 2 : ℝ) ^ R) := by
        refine le_trans ?_ hfail_r₀
        rw [pmfProb_eq_tsum, pmfProb_eq_tsum]
        refine CompleteLattice.summable.tsum_le_tsum (fun p ↦ ?_) CompleteLattice.summable
        by_cases hzero : ampDoublingUpTo hN R r₀ x p = 0
        · simp [hzero]
        · rcases ampDoublingUpTo_support hN R r₀ x p (Function.mem_support.mpr hzero) with ⟨_, hqB⟩
          by_cases h1 : p.1.isSome ∧ p.2 ≤ B
          · simp [h1]
          · have hnone : p.1 = none := by
              cases ho : p.1 with
              | none => rfl
              | some i => exact (h1 ⟨by simp [ho], hqB⟩).elim
            simp [hnone]
      exact pmfProb_ge_of_fail_le _ _ (by positivity) hcompl
    have hmono := ampDoublingUpTo_mono_success hN R (targetScale_le_maxScale N (weight x)) x B
    have hfinal :
        pmfProb (ampGroverSearch hN R x) (fun p ↦ p.1.isSome ∧ p.2 ≤ B) ≤
          pmfProb (ampGroverSearch hN R x)
            (fun p ↦ (∃ i, p.1 = some i ∧ x i = true) ∧
              (p.2 : ℝ) ≤ 48 * (R : ℝ) * Real.sqrt ((N : ℝ) / (weight x : ℝ))) := by
      rw [pmfProb_eq_tsum, pmfProb_eq_tsum]
      refine CompleteLattice.summable.tsum_le_tsum (fun p ↦ ?_) CompleteLattice.summable
      by_cases hzero : ampGroverSearch hN R x p = 0
      · simp [hzero]
      · split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          rcases h1 with ⟨hsome, hqB⟩
          rcases Option.isSome_iff_exists.mp hsome with ⟨i, hi⟩
          have hxi := (hsup p (Function.mem_support.mpr hzero)).1 i hi
          have hqR : (p.2 : ℝ) ≤ B := by exact_mod_cast hqB
          exact h2 ⟨⟨i, hi, hxi⟩, hqR.trans hB_le⟩
        · exact bot_le
        · exact le_rfl
    exact hsucc_r₀.trans (hmono.trans hfinal)

/-- **Iterative quantum all-item discovery (`quantumFindAll`, `main.tex:594-603`)**:
iterates up to `budget` calls to `ampGroverSearch hN R`, unmarking each discovered item
(`Function.update x i false`) and accumulating total queries. Stops early upon `none`. -/
noncomputable def quantumFindAllLoop {N : ℕ} (hN : 0 < N) (R : ℕ) :
    ℕ → Finset (Fin N) → Cslib.BitString N → PMF (Finset (Fin N) × ℕ)
  | 0, found, _ => PMF.pure (found, 0)
  | budget + 1, found, x =>
    (ampGroverSearch hN R x).bind fun p ↦
      match p.1 with
      | none => PMF.pure (found, p.2)
      | some i =>
        (quantumFindAllLoop hN R budget (insert i found) (Function.update x i false)).map
          fun res ↦ (res.1, p.2 + res.2)

/-- Discovers all marked items in `x : BitString N` (assuming `weight x ≤ M`) using up to
`M + 1` calls to `ampGroverSearch` (`≤ M` discoveries + `1` termination check). -/
noncomputable def quantumFindAll {N : ℕ} (hN : 0 < N) (M R : ℕ) (x : Cslib.BitString N) :
    PMF (Finset (Fin N) × ℕ) :=
  quantumFindAllLoop hN R (M + 1) ∅ x

/-- Exact Monte Carlo amplification repetition count `⌈ln (M / δ) / ln 2⌉ + 1` guaranteeing
`(1 / 2) ^ R ≤ δ / M` (`Remark 2`, `main.tex:599-603`). -/
noncomputable def monteCarloReps (M : ℕ) (δ : ℝ) : ℕ :=
  Nat.ceil (Real.log ((M : ℝ) / δ) / Real.log 2) + 1

theorem half_pow_monteCarloReps_le {M : ℕ} (hM : 1 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    (1 / 2 : ℝ) ^ monteCarloReps M δ ≤ δ / (M : ℝ) := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR_ge : Real.log ((M : ℝ) / δ) / Real.log 2 ≤ (monteCarloReps M δ : ℝ) := by
    dsimp [monteCarloReps]
    push_cast
    linarith [Nat.le_ceil (Real.log ((M : ℝ) / δ) / Real.log 2)]
  have h1 : Real.log ((M : ℝ) / δ) ≤ (monteCarloReps M δ : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2).mp hR_ge
  have hexp : (M : ℝ) / δ ≤ (2 : ℝ) ^ monteCarloReps M δ := by
    calc (M : ℝ) / δ = Real.exp (Real.log ((M : ℝ) / δ)) :=
          (Real.exp_log (div_pos hM' hδ)).symm
      _ ≤ Real.exp ((monteCarloReps M δ : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h1
      _ = Real.exp (Real.log 2 * (monteCarloReps M δ : ℝ)) := by rw [mul_comm]
      _ = (2 : ℝ) ^ monteCarloReps M δ := by
          rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
  rw [one_div, inv_pow, inv_le_comm₀ (by positivity) (div_pos hδ hM'), inv_div]
  exact hexp

theorem monteCarloReps_le {M : ℕ} (hM : 1 ≤ M) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (monteCarloReps M δ : ℝ) ≤ 2 * (Real.log ((M : ℝ) / δ) + 1) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hdiv_ge : (1 : ℝ) ≤ (M : ℝ) / δ := (one_le_div hδ).mpr (hδ1.trans hM')
  have hlog_nn : 0 ≤ Real.log ((M : ℝ) / δ) := Real.log_nonneg hdiv_ge
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hceil : (Nat.ceil (Real.log ((M : ℝ) / δ) / Real.log 2) : ℝ) <
      Real.log ((M : ℝ) / δ) / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hlog_nn (by linarith))
  have hdiv_le : Real.log ((M : ℝ) / δ) / Real.log 2 ≤ 2 * Real.log ((M : ℝ) / δ) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  dsimp [monteCarloReps]
  push_cast
  linarith

theorem monteCarloReps_const_err_le {M : ℕ} (hM : 2 ≤ M) :
    (monteCarloReps M (1 / 3) : ℝ) ≤ 14 * Real.log (M : ℝ) := by
  have h1 := monteCarloReps_le (by omega : 1 ≤ M) (by norm_num : (0 : ℝ) < 1 / 3)
    (by norm_num : (1 / 3 : ℝ) ≤ 1)
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogM : (1 / 2 : ℝ) ≤ Real.log (M : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) hM')
  have hlog3 : Real.log 3 ≤ 2 := by
    have : (3 : ℝ) ≤ Real.exp 2 := by
      have h2 := Real.add_one_le_exp (1 : ℝ)
      have hsq : (2 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      rw [← Real.exp_nat_mul] at hsq
      norm_num at hsq
      linarith
    calc Real.log 3 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) this
      _ = 2 := Real.log_exp 2
  have hlog_eq : Real.log ((M : ℝ) / (1 / 3 : ℝ)) = Real.log (M : ℝ) + Real.log 3 := by
    rw [div_div_eq_mul_div, div_one, Real.log_mul (by positivity) (by norm_num)]
  rw [hlog_eq] at h1
  linarith

private theorem quantumFindAllLoop_spec {N : ℕ} (hN : 0 < N) (R : ℕ) :
    ∀ (k budget : ℕ) (found : Finset (Fin N)) (x : Cslib.BitString N),
      weight x = k → k ≤ budget → Disjoint found (activeInputs x) →
      ENNReal.ofReal (1 - (k : ℝ) * (1 / 2 : ℝ) ^ R) ≤
        pmfProb (quantumFindAllLoop hN R (budget + 1) found x)
          (fun res ↦ res.1 = found ∪ activeInputs x ∧
            (res.2 : ℝ) ≤ 48 * (R : ℝ) *
              (Real.sqrt N + ∑ j ∈ Finset.Icc 1 k, Real.sqrt ((N : ℝ) / (j : ℝ)))) := by
  classical
  intro k
  induction k with
  | zero =>
    intro budget found x hw0 _ _
    have hact0 : activeInputs x = ∅ := Finset.card_eq_zero.mp (by rw [card_activeInputs, hw0])
    simp only [Nat.cast_zero, zero_mul, sub_zero, ENNReal.ofReal_one, Finset.Icc_eq_empty_of_lt
      (by omega : 0 < 1), Finset.sum_empty, add_zero, hact0, Finset.union_empty]
    rw [quantumFindAllLoop]
    have hzero := (ampGroverSearch_spec hN R x).2.1 hw0
    have h := pmfProb_bind_ge (q := 1) (ampGroverSearch hN R x)
      (fun p ↦ match p.1 with
        | none => PMF.pure (found, p.2)
        | some i => (quantumFindAllLoop hN R budget (insert i found)
            (Function.update x i false)).map fun res ↦ (res.1, p.2 + res.2))
      (fun p ↦ p.1 = none ∧ (p.2 : ℝ) ≤ 48 * (R : ℝ) * Real.sqrt N)
      (fun res ↦ res.1 = found ∧ (res.2 : ℝ) ≤ 48 * (R : ℝ) * Real.sqrt N)
      (by rw [hzero]) (by
        rintro ⟨o, q⟩ ⟨ho, hq⟩
        subst ho
        exact (pmfProb_pure_of_true ⟨rfl, hq⟩).ge)
    simpa using h
  | succ k ih =>
    intro budget found x hwk hk_le hdisj
    have hbudget : 1 ≤ budget := by omega
    obtain ⟨b', rfl⟩ : ∃ b', budget = b' + 1 := ⟨budget - 1, by omega⟩
    have hsucc_call := (ampGroverSearch_spec hN R x).2.2 (by omega : 1 ≤ weight x)
    rw [hwk] at hsucc_call
    let P₁ : Option (Fin N) × ℕ → Prop :=
      fun p ↦ (∃ i, p.1 = some i ∧ x i = true) ∧
        (p.2 : ℝ) ≤ 48 * (R : ℝ) * Real.sqrt ((N : ℝ) / ((k + 1 : ℕ) : ℝ))
    let Q : Finset (Fin N) × ℕ → Prop :=
      fun res ↦ res.1 = found ∪ activeInputs x ∧
        (res.2 : ℝ) ≤ 48 * (R : ℝ) *
          (Real.sqrt N + ∑ j ∈ Finset.Icc 1 (k + 1), Real.sqrt ((N : ℝ) / (j : ℝ)))
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hbind := pmfProb_bind_ge (ampGroverSearch hN R x)
      (fun p ↦ match p.1 with
        | none => PMF.pure (found, p.2)
        | some i => (quantumFindAllLoop hN R (b' + 1) (insert i found)
            (Function.update x i false)).map fun res ↦ (res.1, p.2 + res.2))
      P₁ Q hsucc_call (by
        rintro ⟨o, q⟩ ⟨⟨i, rfl, hxi⟩, hqle⟩
        have hw' : weight (Function.update x i false) = k := by
          have := Cslib.BitString.weight_update_false hxi
          omega
        have hact' : activeInputs (Function.update x i false) = (activeInputs x).erase i := by
          ext j
          simp only [mem_activeInputs, Finset.mem_erase, Function.update]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        have hdisj' : Disjoint (insert i found) (activeInputs (Function.update x i false)) := by
          rw [hact', Finset.disjoint_insert_left]
          exact ⟨Finset.notMem_erase i _, hdisj.mono_right (Finset.erase_subset i _)⟩
        have hunion' : insert i found ∪ activeInputs (Function.update x i false) =
            found ∪ activeInputs x := by
          rw [hact', Finset.insert_union, ← Finset.union_insert,
            Finset.insert_erase ((mem_activeInputs x i).mpr hxi)]
        have hih := ih b' (insert i found) (Function.update x i false) hw' (by omega) hdisj'
        refine hih.trans ?_
        rw [pmfProb_map]
        refine pmfProb_mono _ ?_
        rintro ⟨S, q₂⟩ ⟨rfl, hq₂⟩
        refine ⟨hunion', ?_⟩
        rw [hIcc, Finset.sum_insert (by simp)]
        push_cast at hqle ⊢
        linarith)
    refine le_trans ?_ hbind
    set ε := (1 / 2 : ℝ) ^ R
    have hε0 : 0 ≤ ε := by positivity
    by_cases hbig : 1 ≤ ((k + 1 : ℕ) : ℝ) * ε
    · rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]
      exact bot_le
    · have hk1 : (k : ℝ) * ε ≤ 1 := by push_cast at hbig; linarith
      have hε1 : ε ≤ 1 := by push_cast at hbig; nlinarith
      rw [← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg ε)]

/-- **Remark 2 (Monte Carlo amplified quantum discovery of all marked items)**
(`\label{remark:monteCarlo}`, `main.tex:599-603`):
for `N ≥ 1`, `M ≥ 1`, error tolerance `δ ∈ (0, 1]`, `R = monteCarloReps M δ`, and any
`x : BitString N` with `weight x ≤ M`, `quantumFindAll hN M R x` discovers the exact active
set `activeInputs x` in at most `144 * R * √(N * max (weight x) 1)` queries
(`≤ 288 * √(N * M) * (ln (M / δ) + 1)`) with probability at least `1 - δ`. -/
theorem quantumFindAll_spec {N M : ℕ} (hN : 0 < N) (hM : 1 ≤ M) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (x : Cslib.BitString N) (hw : weight x ≤ M) :
    ENNReal.ofReal (1 - δ) ≤
      pmfProb (quantumFindAll hN M (monteCarloReps M δ) x)
        (fun res ↦ res.1 = activeInputs x ∧
          (res.2 : ℝ) ≤ 288 * Real.sqrt ((N : ℝ) * (max (weight x) 1 : ℕ)) *
            (Real.log ((M : ℝ) / δ) + 1)) := by
  classical
  set R := monteCarloReps M δ
  have hloop := quantumFindAllLoop_spec hN R (weight x) M ∅ x rfl hw (Finset.disjoint_empty_left _)
  have hprob_le : (weight x : ℝ) * (1 / 2 : ℝ) ^ R ≤ δ := by
    have hhalf := half_pow_monteCarloReps_le hM hδ0
    have hwR : (weight x : ℝ) ≤ (M : ℝ) := by exact_mod_cast hw
    have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    calc (weight x : ℝ) * (1 / 2 : ℝ) ^ R
        ≤ (M : ℝ) * (δ / (M : ℝ)) :=
            mul_le_mul hwR hhalf (by positivity) (Nat.cast_nonneg M)
      _ = δ := mul_div_cancel₀ δ hM'.ne'
  have h1 : ENNReal.ofReal (1 - δ) ≤
      ENNReal.ofReal (1 - (weight x : ℝ) * (1 / 2 : ℝ) ^ R) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  refine h1.trans (hloop.trans (pmfProb_mono _ ?_))
  rintro ⟨S, q⟩ ⟨hS, hq⟩
  refine ⟨by simpa using hS, ?_⟩
  have hsum : ∑ j ∈ Finset.Icc 1 (weight x), Real.sqrt ((N : ℝ) / (j : ℝ)) ≤
      2 * Real.sqrt ((N : ℝ) * (weight x : ℝ)) := by
    have hrew :
        ∑ j ∈ Finset.Icc 1 (weight x), Real.sqrt ((N : ℝ) / (j : ℝ)) =
          Real.sqrt (N : ℝ) * ∑ j ∈ Finset.Icc 1 (weight x), (Real.sqrt (j : ℝ))⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [Real.sqrt_div (Nat.cast_nonneg N), div_eq_mul_inv]
    rw [hrew, Real.sqrt_mul (Nat.cast_nonneg N)]
    have hs := sum_inv_sqrt_le (weight x)
    nlinarith [Real.sqrt_nonneg (N : ℝ)]
  have hsqrt_le : Real.sqrt (N : ℝ) + 2 * Real.sqrt ((N : ℝ) * (weight x : ℝ)) ≤
      3 * Real.sqrt ((N : ℝ) * (max (weight x) 1 : ℕ)) := by
    have hN_le : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) * (max (weight x) 1 : ℕ)) := by
      refine Real.sqrt_le_sqrt ?_
      have h1 : (1 : ℝ) ≤ ((max (weight x) 1 : ℕ) : ℝ) := by
        exact_mod_cast le_max_right (weight x) 1
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hw_le : Real.sqrt ((N : ℝ) * (weight x : ℝ)) ≤
        Real.sqrt ((N : ℝ) * (max (weight x) 1 : ℕ)) := by
      refine Real.sqrt_le_sqrt ?_
      have h2 : (weight x : ℝ) ≤ ((max (weight x) 1 : ℕ) : ℝ) := by
        exact_mod_cast le_max_left (weight x) 1
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    linarith
  have hR_le := monteCarloReps_le hM hδ0 hδ1
  have hsqrt_nn : (0 : ℝ) ≤ Real.sqrt ((N : ℝ) * (max (weight x) 1 : ℕ)) := Real.sqrt_nonneg _
  have hlog_nn : (0 : ℝ) ≤ Real.log ((M : ℝ) / δ) + 1 := by
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hdiv : (1 : ℝ) ≤ (M : ℝ) / δ := (one_le_div hδ0).mpr (hδ1.trans hM')
    linarith [Real.log_nonneg hdiv]
  calc (q : ℝ) ≤ 48 * (R : ℝ) * (Real.sqrt N + 2 * Real.sqrt ((N : ℝ) * (weight x : ℝ))) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) R]
    _ ≤ 48 * (R : ℝ) * (3 * Real.sqrt ((N : ℝ) * (max (weight x) 1 : ℕ))) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) R]
    _ = 144 * (R : ℝ) * Real.sqrt ((N : ℝ) * (max (weight x) 1 : ℕ)) := by ring
    _ ≤ 144 * (2 * (Real.log ((M : ℝ) / δ) + 1)) *
          Real.sqrt ((N : ℝ) * (max (weight x) 1 : ℕ)) := by
          nlinarith
    _ = 288 * Real.sqrt ((N : ℝ) * (max (weight x) 1 : ℕ)) * (Real.log ((M : ℝ) / δ) + 1) := by
          ring

/-- Constant-error (`δ = 1 / 3`) specialization of Remark 2 (`main.tex:599-603`):
for `N ≥ 1`, `M ≥ 2`, and `weight x ≤ M`, `quantumFindAll` finds all active inputs with
probability at least `2 / 3` using at most `2016 * √(N * M) * ln M` queries (`O(√(N * M) ln M)`),
and when `M = weight x ≥ 2`, at most `2016 * √(N * k) * ln k` (`O(√(N * k) ln k)`). -/
theorem quantumFindAll_spec_const_err {N M : ℕ} (hN : 0 < N) (hM : 2 ≤ M)
    (x : Cslib.BitString N) (hw : weight x ≤ M) :
    ENNReal.ofReal (2 / 3) ≤
      pmfProb (quantumFindAll hN M (monteCarloReps M (1 / 3)) x)
        (fun res ↦ res.1 = activeInputs x ∧
          (res.2 : ℝ) ≤ 2016 * Real.sqrt ((N : ℝ) * (M : ℝ)) * Real.log (M : ℝ)) := by
  classical
  have h1 := quantumFindAllLoop_spec hN (monteCarloReps M (1 / 3)) (weight x) M ∅ x rfl hw
    (Finset.disjoint_empty_left _)
  have hprob_le : (weight x : ℝ) * (1 / 2 : ℝ) ^ monteCarloReps M (1 / 3) ≤ 1 / 3 := by
    have hhalf := half_pow_monteCarloReps_le (by omega : 1 ≤ M) (by norm_num : (0 : ℝ) < 1 / 3)
    have hwR : (weight x : ℝ) ≤ (M : ℝ) := by exact_mod_cast hw
    have hM' : (0 : ℝ) < M := by positivity
    calc _ ≤ (M : ℝ) * ((1 / 3 : ℝ) / (M : ℝ)) :=
            mul_le_mul hwR hhalf (by positivity) (Nat.cast_nonneg M)
      _ = 1 / 3 := mul_div_cancel₀ _ hM'.ne'
  have h23 : ENNReal.ofReal (2 / 3) ≤
      ENNReal.ofReal (1 - (weight x : ℝ) * (1 / 2 : ℝ) ^ monteCarloReps M (1 / 3)) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  refine h23.trans (h1.trans (pmfProb_mono _ ?_))
  rintro ⟨S, q⟩ ⟨hS, hq⟩
  refine ⟨by simpa using hS, ?_⟩
  have hsum : ∑ j ∈ Finset.Icc 1 (weight x), Real.sqrt ((N : ℝ) / (j : ℝ)) ≤
      2 * Real.sqrt ((N : ℝ) * (weight x : ℝ)) := by
    have hrew :
        ∑ j ∈ Finset.Icc 1 (weight x), Real.sqrt ((N : ℝ) / (j : ℝ)) =
          Real.sqrt (N : ℝ) * ∑ j ∈ Finset.Icc 1 (weight x), (Real.sqrt (j : ℝ))⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [Real.sqrt_div (Nat.cast_nonneg N), div_eq_mul_inv]
    rw [hrew, Real.sqrt_mul (Nat.cast_nonneg N)]
    nlinarith [sum_inv_sqrt_le (weight x), Real.sqrt_nonneg (N : ℝ)]
  have hN_le : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) * (M : ℝ)) := by
    refine Real.sqrt_le_sqrt ?_
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hw_le : Real.sqrt ((N : ℝ) * (weight x : ℝ)) ≤ Real.sqrt ((N : ℝ) * (M : ℝ)) := by
    refine Real.sqrt_le_sqrt ?_
    have hwR : (weight x : ℝ) ≤ (M : ℝ) := by exact_mod_cast hw
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hR := monteCarloReps_const_err_le hM
  have hsqrt_nn : (0 : ℝ) ≤ Real.sqrt ((N : ℝ) * (M : ℝ)) := Real.sqrt_nonneg _
  nlinarith [Nat.cast_nonneg (α := ℝ) (monteCarloReps M (1 / 3))]

end Papers.arxiv_2103_09818
