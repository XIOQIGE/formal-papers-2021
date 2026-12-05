module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Émilie Charlier, Célia Cisternino,
   "Expansions in Cantor real bases", arXiv:2102.07722, https://arxiv.org/abs/2102.07722, DOI:
   https://doi.org/10.1007/s00605-021-01598-6. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_07722.Automaton
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Worked Examples in Cantor Real Bases and Alternate Bases

Formalization of all worked numerical, Thue–Morse, integer-periodic, Parry admissibility,
non-uniqueness, and sofic-automaton examples in Émilie Charlier and Célia Cisternino,
*Expansions in Cantor real bases* (`arXiv:2102.07722`).

## Main declarations

* `CantorRealBase.rawIterBetaMap`, `rawGreedy`, `nonConvergentSeq`: non-Cantor vs. Cantor base
  comparison (`1 + 2^{-(n+1)}` vs. `2 + 2^{-(n+1)}`).
* `CantorRealBase.thueMorseBase_greedy`, `sqrt13AltBase_greedy`, `sqrt13AltBase_not_greedy_3_10`:
  Thue–Morse and `(√13, α, β, ...)` examples.
* `CantorRealBase.base3PhiPhi`, `base3PhiPhi_greedy_shifts`, `base3PhiPhi_quasiGreedyOne_shifts`,
  `word210110_eq_greedy_base3PhiPhi`: the alternate base `(3, φ, φ)^ω`.
* `CantorRealBase.shift_greedy_one_of_alternate_natCast`,
  `shift_quasiGreedyOne_eq_periodicWord_of_alternate_natCast`: integer-entry alternate bases.
* `CantorRealBase.base16Sqrt10`, `base16Sqrt10_greedy_quasiGreedy_and_parry`:
  `((16 + 5√10)/9, 9)^ω` and its `cor:Parry1` checks.
* `CantorRealBase.nonUnique_210_bases`, `common_greedy_and_periodic_rep_examples`:
  non-uniqueness and non-combinatoriality examples.
* `CantorRealBase.basePhi2Sqrt5`, `basePhi2Sqrt5_greedy_and_isSofic`, `accessibleNFA230503`,
  `accepts_accessibleNFA230503_eq`: `(φ^2, 3 + √5)^ω`, its sofic `β`-shift, and the 6-state
  accessible NFA recognizing `Fac(Σ_β)`.

## Source correspondence

Corresponds to `CharlierCisternino2020.tex` (`arXiv:2102.07722`),
Examples in Section 3 (`ex:3phiphi`), Section 4 (`ex2:3phiphi`), Section 5, Section 7.2
(`ex:110`), and Section 7.3 (`fig:Automaton-230-503`, `fig:Automaton-230-503-accessible`).

## Formalization Notes

At `CharlierCisternino2020.tex` L285–286, Item 2 claims that for
`β = (√13, (1 + √13)/2, (5 + √13)/6, (1 + √13)/2, (5 + √13)/6, ...)`, `d_β(1) = 3(10)^ω`.
In fact `d_β(1) = 3101010^ω = padZero [3, 1, 0, 1, 0, 1]` (exact remainder `0` at step `5`, since
`((1 + √13)/2) * ((√13 - 1)/6) = 1`), whereas `val_β(3(10)^ω) = (29 + √13)/(9√13) > 1`.
Both the refutation (`sqrt13AltBase_not_greedy_3_10`) and sharp repair (`sqrt13AltBase_greedy`)
are proved below.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2102_07722

namespace CantorRealBase

/-! ### Shared periodic-base constructors and computation helpers -/

private lemma period2_eq {a b : ℝ} (n : ℕ) :
    (if (n + 2) % 2 = 0 then a else b) = if n % 2 = 0 then a else b := by simp

/-- Construct an alternate base of length `2` from two real numbers `a, b > 1`. -/
def ofPeriodic2 (a b : ℝ) (ha : 1 < a) (hb : 1 < b) : CantorRealBase :=
  ofPeriodic (fun n ↦ if n % 2 = 0 then a else b) 2 Nat.zero_lt_two
    (fun n ↦ by split_ifs <;> assumption) period2_eq

theorem ofPeriodic2_def (a b : ℝ) (ha : 1 < a) (hb : 1 < b) (n : ℕ) :
    ofPeriodic2 a b ha hb n = if n % 2 = 0 then a else b :=
  ofPeriodic_apply _ 2 Nat.zero_lt_two _ period2_eq n

@[simp] theorem ofPeriodic2_apply_even (a b : ℝ) (ha : 1 < a) (hb : 1 < b) {n : ℕ}
    (hn : n % 2 = 0) : ofPeriodic2 a b ha hb n = a := by simp [ofPeriodic2_def, hn]

@[simp] theorem ofPeriodic2_apply_odd (a b : ℝ) (ha : 1 < a) (hb : 1 < b) {n : ℕ}
    (hn : n % 2 = 1) : ofPeriodic2 a b ha hb n = b := by simp [ofPeriodic2_def, hn]

theorem isAlternate_ofPeriodic2 (a b : ℝ) (ha : 1 < a) (hb : 1 < b) :
    (ofPeriodic2 a b ha hb).IsAlternate 2 :=
  isAlternate_ofPeriodic _ 2 Nat.zero_lt_two _ period2_eq

theorem shift_one_ofPeriodic2 (a b : ℝ) (ha : 1 < a) (hb : 1 < b) :
    (ofPeriodic2 a b ha hb).shift 1 = ofPeriodic2 b a hb ha := by
  ext n; simp only [shift_apply, ofPeriodic2_def]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]

theorem shift_even_ofPeriodic2 (a b : ℝ) (ha : 1 < a) (hb : 1 < b) (m : ℕ) :
    (ofPeriodic2 a b ha hb).shift (2 * m) = ofPeriodic2 a b ha hb :=
  (isAlternate_ofPeriodic2 a b ha hb).shift_eq_self_of_dvd (dvd_mul_right 2 m)

private lemma period3_eq {a b c : ℝ} (n : ℕ) :
    (if (n + 3) % 3 = 0 then a else if (n + 3) % 3 = 1 then b else c) =
      if n % 3 = 0 then a else if n % 3 = 1 then b else c := by simp

/-- Construct an alternate base of length `3` from three real numbers `a, b, c > 1`. -/
def ofPeriodic3 (a b c : ℝ) (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) : CantorRealBase :=
  ofPeriodic (fun n ↦ if n % 3 = 0 then a else if n % 3 = 1 then b else c) 3 (by norm_num)
    (fun n ↦ by split_ifs <;> assumption) period3_eq

theorem ofPeriodic3_def (a b c : ℝ) (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (n : ℕ) :
    ofPeriodic3 a b c ha hb hc n =
      if n % 3 = 0 then a else if n % 3 = 1 then b else c :=
  ofPeriodic_apply _ 3 (by norm_num) _ period3_eq n

@[simp] theorem ofPeriodic3_apply_zero (a b c : ℝ) (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    {n : ℕ} (hn : n % 3 = 0) : ofPeriodic3 a b c ha hb hc n = a := by simp [ofPeriodic3_def, hn]

@[simp] theorem ofPeriodic3_apply_one (a b c : ℝ) (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    {n : ℕ} (hn : n % 3 = 1) : ofPeriodic3 a b c ha hb hc n = b := by simp [ofPeriodic3_def, hn]

@[simp] theorem ofPeriodic3_apply_two (a b c : ℝ) (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    {n : ℕ} (hn : n % 3 = 2) : ofPeriodic3 a b c ha hb hc n = c := by simp [ofPeriodic3_def, hn]

theorem isAlternate_ofPeriodic3 (a b c : ℝ) (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    (ofPeriodic3 a b c ha hb hc).IsAlternate 3 :=
  isAlternate_ofPeriodic _ 3 (by norm_num) _ period3_eq

theorem shift_one_ofPeriodic3 (a b c : ℝ) (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    (ofPeriodic3 a b c ha hb hc).shift 1 = ofPeriodic3 b c a hb hc ha := by
  ext n; simp only [shift_apply, ofPeriodic3_def]
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> simp [Nat.add_mod, h]

private lemma sqrt5_bounds : (11 / 5 : ℝ) < √5 ∧ √5 < (9 / 4 : ℝ) ∧ √5 ^ 2 = 5 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num,
    Real.sq_sqrt (by norm_num)⟩

private lemma sqrt10_bounds : (31 / 10 : ℝ) < √10 ∧ √10 < (16 / 5 : ℝ) ∧ √10 ^ 2 = 10 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num,
    Real.sq_sqrt (by norm_num)⟩

private lemma sqrt13_bounds : (3 : ℝ) < √13 ∧ √13 < (4 : ℝ) ∧ √13 ^ 2 = 13 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num,
    Real.sq_sqrt (by norm_num)⟩

private lemma greedy_step {β : CantorRealBase} {x r : ℝ} {n : ℕ}
    (hr : β.iterBetaMap n x = r) (d : ℕ) (r' : ℝ) (heq : β n * r = (d : ℝ) + r')
    (hnn : 0 ≤ r') (hlt : r' < 1) : β.greedy x n = d ∧ β.iterBetaMap (n + 1) x = r' := by
  have hfl : Nat.floor (β n * r) = d :=
    (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) d])).2 ⟨by linarith, by linarith⟩
  refine ⟨by rw [greedy_apply, hr, hfl], ?_⟩
  rw [iterBetaMap_succ, Dynamics.betaMap_apply, hr, heq]
  exact Int.fract_eq_iff.2 ⟨hnn, hlt, (d : ℤ), by push_cast; ring⟩

private lemma greedy_eq_padZero_of_iterBetaMap_zero {β : CantorRealBase} {x : ℝ}
    {w : List ℕ} (hu : ∀ i : Fin w.length, β.greedy x i = w[i])
    (hz : β.iterBetaMap w.length x = 0) : β.greedy x = padZero w := by
  ext n; rcases lt_or_ge n w.length with hn | hn
  · rw [padZero_apply_of_lt hn]; exact hu ⟨n, hn⟩
  · rw [padZero_apply_of_le hn, greedy_apply, show n = w.length + (n - w.length) by omega,
      iterBetaMap_add, hz, iterBetaMap_zero_right, mul_zero, Nat.floor_zero]

private lemma greedy_eq_ultPeriodicWord_of_iterBetaMap_eq {β : CantorRealBase} {x : ℝ}
    {u w : List ℕ} (hw : w ≠ []) (hper : ∀ n ≥ u.length, β (n + w.length) = β n)
    (heq : β.iterBetaMap (u.length + w.length) x = β.iterBetaMap u.length x)
    (hu : ∀ i : Fin u.length, β.greedy x i = u[i])
    (hw_d : ∀ j : Fin w.length, β.greedy x (u.length + j) = w[j]) :
    β.greedy x = ultPeriodicWord u w hw := by
  have hrem : ∀ k, β.iterBetaMap (u.length + w.length + k) x = β.iterBetaMap (u.length + k) x := by
    intro k; induction k with
    | zero => exact heq
    | succ k ih =>
      have ha : u.length + w.length + k = u.length + k + w.length := by omega
      rw [show u.length + w.length + (k + 1) = (u.length + w.length + k) + 1 by omega,
        show u.length + (k + 1) = (u.length + k) + 1 by omega, iterBetaMap_succ, iterBetaMap_succ,
        ha, hper (u.length + k) (by omega), ← ha, ih]
  have hdg : ∀ k, β.greedy x (u.length + w.length + k) = β.greedy x (u.length + k) := fun k ↦ by
    have ha : u.length + w.length + k = u.length + k + w.length := by omega
    rw [greedy_apply, greedy_apply, ha, hper (u.length + k) (by omega), ← ha, hrem k]
  have hmod : ∀ q r, β.greedy x (u.length + (w.length * q + r)) = β.greedy x (u.length + r) := by
    intro q r; induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, show u.length + (w.length * q + w.length + r) =
        u.length + w.length + (w.length * q + r) by omega, hdg, ih]
  ext n; rcases lt_or_ge n u.length with hn | hn
  · rw [ultPeriodicWord_apply_of_lt hw hn]; exact hu ⟨n, hn⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = u.length + k := ⟨n - u.length, by omega⟩
    rw [ultPeriodicWord_apply_add, List.periodicWord_def]
    conv_lhs => rw [← Nat.div_add_mod k w.length, hmod]
    exact hw_d ⟨k % w.length, Nat.mod_lt k (List.length_pos_iff.2 hw)⟩

private lemma greedy_padZero2 (β : CantorRealBase) (x : ℝ) (d₀ d₁ : ℕ) (r₁ : ℝ)
    (h0 : β 0 * x = (d₀ : ℝ) + r₁) (hr1 : 0 ≤ r₁ ∧ r₁ < 1)
    (h1 : β 1 * r₁ = (d₁ : ℝ) + 0) : β.greedy x = padZero [d₀, d₁] := by
  have ⟨g0, r1s⟩ := greedy_step (β.iterBetaMap_zero x) d₀ r₁ h0 hr1.1 hr1.2
  have ⟨g1, r2s⟩ := greedy_step r1s d₁ 0 h1 le_rfl zero_lt_one
  exact greedy_eq_padZero_of_iterBetaMap_zero
    (fun ⟨i, hi⟩ ↦ match i, hi with | 0, _ => g0 | 1, _ => g1 | _ + 2, hi => absurd hi (by simp))
    r2s

private lemma greedy_ultPeriodic12 (β : CantorRealBase) (x : ℝ) (d₀ d₁ d₂ : ℕ) (r₁ r₂ : ℝ)
    (hper : ∀ n ≥ 1, β (n + 2) = β n)
    (h0 : β 0 * x = (d₀ : ℝ) + r₁) (hr1 : 0 ≤ r₁ ∧ r₁ < 1)
    (h1 : β 1 * r₁ = (d₁ : ℝ) + r₂) (hr2 : 0 ≤ r₂ ∧ r₂ < 1)
    (h2 : β 2 * r₂ = (d₂ : ℝ) + r₁) :
    β.greedy x = ultPeriodicWord [d₀] [d₁, d₂] (by simp) := by
  have ⟨g0, r1s⟩ := greedy_step (β.iterBetaMap_zero x) d₀ r₁ h0 hr1.1 hr1.2
  have ⟨g1, r2s⟩ := greedy_step r1s d₁ r₂ h1 hr2.1 hr2.2
  have ⟨g2, r3s⟩ := greedy_step r2s d₂ r₁ h2 hr1.1 hr1.2
  exact greedy_eq_ultPeriodicWord_of_iterBetaMap_eq (by simp) hper (r3s.trans r1s.symm)
    (fun ⟨i, hi⟩ ↦ match i, hi with | 0, _ => g0 | _ + 1, hi => absurd hi (by simp))
    (fun ⟨j, hj⟩ ↦ match j, hj with | 0, _ => g1 | 1, _ => g2 | _ + 2, hj => absurd hj (by simp))

private lemma finiteLen_padZero_of_last_pos {w : List ℕ} (hw : w ≠ [])
    (hlast : 0 < w[w.length - 1]'(Nat.sub_lt (List.length_pos_iff.2 hw) Nat.zero_lt_one)) :
    finiteLen (padZero w) = w.length := by
  refine (finiteLen_eq_iff (isFiniteWord_padZero w)).2
    ⟨fun _ hn ↦ padZero_apply_of_le hn, fun hpos ↦ ?_⟩
  rw [padZero_apply_of_lt (Nat.sub_lt hpos zero_lt_one)]; exact hlast

private lemma quasiGreedyOne_of_greedy_eq_padZero_singleton {β : CantorRealBase} {d : ℕ}
    (h : β.greedy 1 = padZero [d]) (hd : 0 < d) :
    β.quasiGreedyOne 0 = d - 1 ∧
      ∀ k : ℕ, β.quasiGreedyOne (k + 1) = (β.shift 1).quasiGreedyOne k := by
  have hfin : IsFiniteWord (β.greedy 1) := h ▸ isFiniteWord_padZero [d]
  have hlen : finiteLen (β.greedy 1) = 1 := by
    rw [h]; exact finiteLen_padZero_of_last_pos (by simp) (by simpa using hd)
  refine ⟨?_, fun k ↦ ?_⟩
  · have hq := quasiGreedyOne_apply_sub_one hfin
    rwa [hlen, Nat.sub_self, h, padZero_apply_of_lt (by simp)] at hq
  · have hq := quasiGreedyOne_apply_of_le hfin (k := k + 1) (by rw [hlen]; omega)
    rwa [hlen, Nat.add_sub_cancel] at hq

private lemma isRep_ultPeriodicWord {β : CantorRealBase} {p : ℕ} (hβ : β.IsAlternate p)
    {u w : List ℕ} (hw : w ≠ []) (hdvd : p ∣ w.length) {x : ℝ}
    (heq : β.finVal u + ((β.shift u.length).finVal w * (β.shift u.length).partialProd w.length /
      ((β.shift u.length).partialProd w.length - 1)) / β.partialProd u.length = x) :
    β.IsRep (ultPeriodicWord u w hw) x := by
  rw [ultPeriodicWord_def, ← heq]
  exact (β.isRep_prependWord u (List.periodicWord w hw) _).2
    ((hβ.shift_isAlternate u.length).isRep_periodicWord hw hdvd)

private lemma isRep_ultPeriodicWord_one {β : CantorRealBase} {p : ℕ} (hβ : β.IsAlternate p)
    {u w : List ℕ} (hw : w ≠ []) (hdvd : p ∣ w.length)
    (heq : β.finVal u + ((β.shift u.length).finVal w * (β.shift u.length).partialProd w.length /
      ((β.shift u.length).partialProd w.length - 1)) / β.partialProd u.length = 1) :
    β.IsRep (ultPeriodicWord u w hw) 1 :=
  isRep_ultPeriodicWord hβ hw hdvd heq

/-! ### Example 1 (Section 3): `1 + 2^{-(n+1)}` vs. `2 + 2^{-(n+1)}` -/

/-- Raw iterated `β`-transformation `T_{s_{n-1}} ∘ ⋯ ∘ T_{s_0}(x)` for any sequence `s : ℕ → ℝ`. -/
noncomputable def rawIterBetaMap (s : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x => Dynamics.betaMap (s n) (rawIterBetaMap s n x)

@[simp] theorem rawIterBetaMap_zero (s : ℕ → ℝ) (x : ℝ) : rawIterBetaMap s 0 x = x := by rfl

@[simp] theorem rawIterBetaMap_succ (s : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    rawIterBetaMap s (n + 1) x = Dynamics.betaMap (s n) (rawIterBetaMap s n x) := by rfl

/-- Raw greedy digit sequence `⌊s_n · (T_{s_{n-1}} ∘ ⋯ ∘ T_{s_0})(x)⌋` for `s : ℕ → ℝ`. -/
noncomputable def rawGreedy (s : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (s n * rawIterBetaMap s n x)

theorem rawGreedy_def (s : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    rawGreedy s x n = Nat.floor (s n * rawIterBetaMap s n x) := by rfl

/-- The sequence `α_n = 1 + 2^{-(n+1)}`, whose partial products remain bounded. -/
noncomputable def nonConvergentSeq (n : ℕ) : ℝ := 1 + (1 / 2 : ℝ) ^ (n + 1)

theorem nonConvergentSeq_def (n : ℕ) : nonConvergentSeq n = 1 + (1 / 2 : ℝ) ^ (n + 1) := by rfl

theorem one_lt_nonConvergentSeq (n : ℕ) : 1 < nonConvergentSeq n := by
  rw [nonConvergentSeq_def]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n + 1)]

private lemma nonConvergentSeq_prod_bound :
    ∀ n : ℕ, 1 ≤ n → ∏ i ∈ range n, nonConvergentSeq i ≤ 3 * (1 - (1 / 2 : ℝ) ^ n) := by
  intro n hn; induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [nonConvergentSeq_def]; norm_num
    | succ k =>
      rw [Finset.prod_range_succ]
      have hpos : 0 < nonConvergentSeq (k + 1) := by linarith [one_lt_nonConvergentSeq (k + 1)]
      refine (mul_le_mul_of_nonneg_right (ih (Nat.succ_pos k)) hpos.le).trans ?_
      rw [nonConvergentSeq_def, show k + 1 + 1 = k + 2 by omega]
      have hpow : (1 / 2 : ℝ) ^ (k + 1) = 2 * (1 / 2 : ℝ) ^ (k + 2) := by rw [pow_succ']; ring
      have hpnn : 0 ≤ (1 / 2 : ℝ) ^ (k + 2) := by positivity
      nlinarith [mul_nonneg hpnn hpnn]

theorem prod_nonConvergentSeq_le (n : ℕ) : ∏ i ∈ range n, nonConvergentSeq i ≤ 3 := by
  cases n with
  | zero => simp
  | succ m =>
    have := nonConvergentSeq_prod_bound (m + 1) (Nat.succ_pos m)
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
    linarith

theorem not_tendsto_prod_nonConvergentSeq :
    ¬ Tendsto (fun n ↦ ∏ i ∈ range n, nonConvergentSeq i) atTop atTop := by
  intro ht; obtain ⟨n, hn⟩ := (tendsto_atTop.1 ht 4).exists; linarith [prod_nonConvergentSeq_le n]

theorem not_exists_cantorRealBase_nonConvergentSeq :
    ¬ ∃ β : CantorRealBase, ∀ n : ℕ, β n = nonConvergentSeq n := by
  rintro ⟨β, hβ⟩
  exact not_tendsto_prod_nonConvergentSeq (by simpa [hβ] using β.tendsto_prod_atTop)

theorem rawGreedy_nonConvergentSeq_one : rawGreedy nonConvergentSeq 1 = padZero [1] := by
  have hnn : ∀ k, 0 ≤ nonConvergentSeq (k + 1) *
      ((∏ i ∈ range (k + 1), nonConvergentSeq i) / 3) := fun k ↦
    mul_nonneg (by linarith [one_lt_nonConvergentSeq (k + 1)])
      (div_nonneg (Finset.prod_nonneg fun i _ ↦ by linarith [one_lt_nonConvergentSeq i])
        (by norm_num))
  have hlt : ∀ k, nonConvergentSeq (k + 1) *
      ((∏ i ∈ range (k + 1), nonConvergentSeq i) / 3) < 1 := fun k ↦ by
    have hb := nonConvergentSeq_prod_bound (k + 2) (Nat.succ_pos (k + 1))
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) := by positivity
    rw [Finset.prod_range_succ] at hb; linarith
  have h0 : nonConvergentSeq 0 = 3 / 2 := by rw [nonConvergentSeq_def]; norm_num
  have hrec : ∀ n, 1 ≤ n →
      rawIterBetaMap nonConvergentSeq n 1 = (∏ i ∈ range n, nonConvergentSeq i) / 3 := by
    intro n hn; induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        rw [rawIterBetaMap_succ, rawIterBetaMap_zero, Dynamics.betaMap_apply,
          Finset.prod_range_one, h0]
        exact Int.fract_eq_iff.2 ⟨by norm_num, by norm_num, (1 : ℤ), by norm_num⟩
      | succ k =>
        rw [rawIterBetaMap_succ, ih (Nat.succ_pos k), Dynamics.betaMap_apply]
        have hfrac : Int.fract (nonConvergentSeq (k + 1) *
            ((∏ i ∈ range (k + 1), nonConvergentSeq i) / 3)) =
              nonConvergentSeq (k + 1) * ((∏ i ∈ range (k + 1), nonConvergentSeq i) / 3) :=
          Int.fract_eq_self.2 ⟨hnn k, hlt k⟩
        rw [hfrac]
        conv_rhs => rw [Finset.prod_range_succ]
        ring
  ext n; cases n with
  | zero =>
    rw [rawGreedy_def, rawIterBetaMap_zero, h0, padZero_apply_of_lt (by simp)]
    exact (Nat.floor_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  | succ m =>
    rw [rawGreedy_def, hrec (m + 1) (Nat.succ_pos m), padZero_apply_of_le (by simp)]
    exact (Nat.floor_eq_iff (hnn m)).2 ⟨by simpa using hnn m, by simpa using hlt m⟩

theorem tsum_rawGreedy_nonConvergentSeq_eq :
    (∑' n : ℕ, (padZero [1] n : ℝ) / ∏ i ∈ range (n + 1), nonConvergentSeq i) = 2 / 3 := by
  have hsingle : ∀ n ∉ ({0} : Finset ℕ),
      (padZero [1] n : ℝ) / ∏ i ∈ range (n + 1), nonConvergentSeq i = 0 := fun n hn ↦ by
    have hn1 : [1].length ≤ n := by simp only [Finset.mem_singleton] at hn; simp; omega
    simp [padZero_apply_of_le hn1]
  rw [tsum_eq_sum hsingle, Finset.sum_singleton, padZero_apply_of_lt (by simp),
    Finset.prod_range_one, nonConvergentSeq_def]
  norm_num

theorem exists_cantorRealBase_two_add_inv_pow :
    ∃ β : CantorRealBase, ∀ n : ℕ, β n = 2 + (1 / 2 : ℝ) ^ (n + 1) := by
  refine ⟨⟨fun n ↦ 2 + (1 / 2 : ℝ) ^ (n + 1), fun n ↦ ?_, ?_⟩, fun _ ↦ rfl⟩
  · linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n + 1)]
  · refine tendsto_atTop_mono (fun n ↦ ?_)
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    calc (2 : ℝ) ^ n = ∏ _i ∈ range n, (2 : ℝ) := by simp
      _ ≤ ∏ i ∈ range n, (2 + (1 / 2 : ℝ) ^ (i + 1)) := Finset.prod_le_prod₀
          (fun _ _ ↦ by norm_num)
          (fun i _ ↦ by linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (i + 1)])

/-! ### Example 2 (Section 3): Thue–Morse and `(√13, α, β, ...)` -/

theorem thueMorseBase_greedy :
    let α := (1 + √13) / 2
    let β := (5 + √13) / 6
    let γ : ℕ → ℝ := fun n ↦ if (Nat.digits 2 n).count 1 % 2 = 0 then α else β
    ∃ B : CantorRealBase, (∀ n, B n = γ n) ∧
      B.greedy 1 = padZero [2, 0, 0, 1, 0, 1, 1] ∧
      (B.shift 1).greedy 1 = padZero [1, 0, 1, 0, 1, 1] ∧
      (B.shift 2).greedy 1 = padZero [1, 1] := by
  intro α β γ; obtain ⟨hs, hs', hsq⟩ := sqrt13_bounds
  have h1γ : ∀ n, 1 < γ n := fun n ↦ by dsimp only [γ, α, β]; split_ifs <;> linarith
  have hfin : (Set.range γ).Finite := (Set.Finite.insert α (Set.finite_singleton β)).subset <| by
    rintro _ ⟨n, rfl⟩; dsimp only [γ]; split_ifs <;> simp
  let B := ofFiniteRange γ h1γ hfin
  have hBeq : ∀ n, B n = γ n := ofFiniteRange_apply γ h1γ hfin
  have h0 : B 0 = α := by rw [hBeq]; simp [γ]
  have h1 : B 1 = β := by rw [hBeq]; simp [γ]
  have h2 : B 2 = β := by rw [hBeq]; simp [γ]
  have h3 : B 3 = α := by rw [hBeq]; simp [γ]
  have h4 : B 4 = β := by rw [hBeq]; simp [γ]
  have h5 : B 5 = α := by rw [hBeq]; simp [γ]
  have h6 : B 6 = α := by rw [hBeq]; simp [γ]
  have hr1 : (√13 - 3) / 2 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hr2 : (√13 - 1) / 6 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hr3 : (√13 + 2) / 9 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have e1 : α * 1 = ((2 : ℕ) : ℝ) + (√13 - 3) / 2 := by dsimp only [α]; norm_num; ring
  have e2 : β * ((√13 - 3) / 2) = ((0 : ℕ) : ℝ) + (√13 - 1) / 6 := by
    dsimp only [β]; ring_nf; rw [hsq]; ring
  have e3 : β * 1 = ((1 : ℕ) : ℝ) + (√13 - 1) / 6 := by dsimp only [β]; norm_num; ring
  have e4 : β * ((√13 - 1) / 6) = ((0 : ℕ) : ℝ) + (√13 + 2) / 9 := by
    dsimp only [β]; ring_nf; rw [hsq]; ring
  have e5 : α * ((√13 + 2) / 9) = ((1 : ℕ) : ℝ) + (√13 - 1) / 6 := by
    dsimp only [α]; ring_nf; rw [hsq]; ring
  have e6 : α * ((√13 - 1) / 6) = ((1 : ℕ) : ℝ) + 0 := by
    dsimp only [α]; ring_nf; rw [hsq]; ring
  have hB0 : B.greedy 1 = padZero [2, 0, 0, 1, 0, 1, 1] := by
    have ⟨g0, r1⟩ := greedy_step (B.iterBetaMap_zero 1) 2 ((√13 - 3) / 2) (h0 ▸ e1) hr1.1 hr1.2
    have ⟨g1, r2⟩ := greedy_step r1 0 ((√13 - 1) / 6) (by rw [h1]; exact e2) hr2.1 hr2.2
    have ⟨g2, r3⟩ := greedy_step r2 0 ((√13 + 2) / 9) (by rw [h2]; exact e4) hr3.1 hr3.2
    have ⟨g3, r4⟩ := greedy_step r3 1 ((√13 - 1) / 6) (by rw [h3]; exact e5) hr2.1 hr2.2
    have ⟨g4, r5⟩ := greedy_step r4 0 ((√13 + 2) / 9) (by rw [h4]; exact e4) hr3.1 hr3.2
    have ⟨g5, r6⟩ := greedy_step r5 1 ((√13 - 1) / 6) (by rw [h5]; exact e5) hr2.1 hr2.2
    have ⟨g6, r7⟩ := greedy_step r6 1 0 (by rw [h6]; exact e6) le_rfl zero_lt_one
    exact greedy_eq_padZero_of_iterBetaMap_zero (fun ⟨i, hi⟩ ↦ match i, hi with
      | 0, _ => g0 | 1, _ => g1 | 2, _ => g2 | 3, _ => g3 | 4, _ => g4 | 5, _ => g5 | 6, _ => g6
      | _ + 7, hi => absurd hi (by simp)) r7
  have hB1 : (B.shift 1).greedy 1 = padZero [1, 0, 1, 0, 1, 1] := by
    have ⟨g0, r1⟩ := greedy_step ((B.shift 1).iterBetaMap_zero 1) 1 ((√13 - 1) / 6)
      (by simp only [shift_apply, Nat.add_zero, h1]; exact e3) hr2.1 hr2.2
    have ⟨g1, r2⟩ := greedy_step r1 0 ((√13 + 2) / 9)
      (by rw [shift_apply, h2]; exact e4) hr3.1 hr3.2
    have ⟨g2, r3⟩ := greedy_step r2 1 ((√13 - 1) / 6)
      (by rw [shift_apply, h3]; exact e5) hr2.1 hr2.2
    have ⟨g3, r4⟩ := greedy_step r3 0 ((√13 + 2) / 9)
      (by rw [shift_apply, h4]; exact e4) hr3.1 hr3.2
    have ⟨g4, r5⟩ := greedy_step r4 1 ((√13 - 1) / 6)
      (by rw [shift_apply, h5]; exact e5) hr2.1 hr2.2
    have ⟨g5, r6⟩ := greedy_step r5 1 0 (by rw [shift_apply, h6]; exact e6) le_rfl zero_lt_one
    exact greedy_eq_padZero_of_iterBetaMap_zero (fun ⟨i, hi⟩ ↦ match i, hi with
      | 0, _ => g0 | 1, _ => g1 | 2, _ => g2 | 3, _ => g3 | 4, _ => g4 | 5, _ => g5
      | _ + 6, hi => absurd hi (by simp)) r6
  have hB2 : (B.shift 2).greedy 1 = padZero [1, 1] :=
    greedy_padZero2 (B.shift 2) 1 1 1 ((√13 - 1) / 6)
      (by simp only [shift_apply, Nat.add_zero, h2]; exact e3) ⟨hr2.1, hr2.2⟩
      (by simpa [shift_apply, h3] using e6)
  exact ⟨B, hBeq, hB0, hB1, hB2⟩

private lemma greedy_alpha_beta_sqrt13 :
    let α := (1 + √13) / 2; let β := (5 + √13) / 6
    ∀ (hα : 1 < α) (hβ : 1 < β),
      (ofPeriodic2 α β hα hβ).greedy 1 = padZero [2, 0, 1] ∧
      (ofPeriodic2 β α hβ hα).greedy 1 = padZero [1, 1] := by
  intro α β hα hβ; obtain ⟨hs, hs', hsq⟩ := sqrt13_bounds
  let A := ofPeriodic2 α β hα hβ; let C := ofPeriodic2 β α hβ hα
  have ⟨g0, r1⟩ := greedy_step (A.iterBetaMap_zero 1) 2 ((√13 - 3) / 2)
    (by simp [A, α]; ring) (by linarith) (by linarith)
  have ⟨g1, r2⟩ := greedy_step r1 0 ((√13 - 1) / 6)
    (by simp only [A, ofPeriodic2_apply_odd _ _ _ _ (by decide : 1 % 2 = 1), β]
        ring_nf; rw [hsq]; ring) (by linarith) (by linarith)
  have ⟨g2, r3⟩ := greedy_step r2 1 0
    (by simp only [A, ofPeriodic2_apply_even _ _ _ _ (by decide : 2 % 2 = 0), α]
        ring_nf; rw [hsq]; ring) le_rfl zero_lt_one
  refine ⟨greedy_eq_padZero_of_iterBetaMap_zero (fun ⟨i, hi⟩ ↦ match i, hi with
      | 0, _ => g0 | 1, _ => g1 | 2, _ => g2 | _ + 3, hi => absurd hi (by simp)) r3,
    greedy_padZero2 C 1 1 1 ((√13 - 1) / 6) (by simp [C, β]; ring)
      ⟨by linarith, by linarith⟩
      (by simp only [C, ofPeriodic2_apply_odd _ _ _ _ (by decide : 1 % 2 = 1), α]
          ring_nf; rw [hsq]; ring)⟩

/-- Sharp repair for the second item of the `√13` example: for `B = (√13, α, β, α, β, ...)`,
`B.greedy 1 = padZero [3, 1, 0, 1, 0, 1]`, while `(B.shift (2m+1)).greedy 1 = padZero [2, 0, 1]`
and `(B.shift (2m+2)).greedy 1 = padZero [1, 1]`. -/
theorem sqrt13AltBase_greedy :
    let α := (1 + √13) / 2; let β := (5 + √13) / 6
    ∃ B : CantorRealBase, B 0 = √13 ∧
      (∀ m : ℕ, B (2 * m + 1) = α ∧ B (2 * m + 2) = β) ∧
      B.greedy 1 = padZero [3, 1, 0, 1, 0, 1] ∧
      ∀ m : ℕ, (B.shift (2 * m + 1)).greedy 1 = padZero [2, 0, 1] ∧
        (B.shift (2 * m + 2)).greedy 1 = padZero [1, 1] := by
  intro α β; obtain ⟨hs, hs', hsq⟩ := sqrt13_bounds
  have hα : 1 < α := by dsimp only [α]; linarith
  have hβ : 1 < β := by dsimp only [β]; linarith
  let seq : ℕ → ℝ := fun n ↦ if n = 0 then √13 else if n % 2 = 1 then α else β
  have h1seq : ∀ n, 1 < seq n := fun n ↦ by dsimp only [seq, α, β]; split_ifs <;> linarith
  have hfin : (Set.range seq).Finite :=
    (Set.Finite.insert √13 (Set.Finite.insert α (Set.finite_singleton β))).subset <| by
      rintro _ ⟨n, rfl⟩; dsimp only [seq]; split_ifs <;> simp
  let B := ofFiniteRange seq h1seq hfin
  have hBeq : ∀ n, B n = seq n := ofFiniteRange_apply seq h1seq hfin
  have h0 : B 0 = √13 := by simp [hBeq, seq]
  have h1 : B 1 = α := by simp [hBeq, seq]
  have h2 : B 2 = β := by simp [hBeq, seq]
  have h3 : B 3 = α := by simp [hBeq, seq]
  have h4 : B 4 = β := by simp [hBeq, seq]
  have h5 : B 5 = α := by simp [hBeq, seq]
  have ⟨g0, r1⟩ := greedy_step (B.iterBetaMap_zero 1) 3 (√13 - 3)
    (by rw [h0]; ring) (by linarith) (by linarith)
  have ⟨g1, r2⟩ := greedy_step r1 1 (4 - √13)
    (by rw [h1]; dsimp only [α]; ring_nf; rw [hsq]; ring) (by linarith) (by linarith)
  have ⟨g2, r3⟩ := greedy_step r2 0 ((7 - √13) / 6)
    (by rw [h2]; dsimp only [β]; ring_nf; rw [hsq]; ring) (by linarith) (by linarith)
  have ⟨g3, r4⟩ := greedy_step r3 1 ((√13 - 3) / 2)
    (by rw [h3]; dsimp only [α]; ring_nf; rw [hsq]; ring) (by linarith) (by linarith)
  have ⟨g4, r5⟩ := greedy_step r4 0 ((√13 - 1) / 6)
    (by rw [h4]; dsimp only [β]; ring_nf; rw [hsq]; ring) (by linarith) (by linarith)
  have ⟨g5, r6⟩ := greedy_step r5 1 0
    (by rw [h5]; dsimp only [α]; ring_nf; rw [hsq]; ring) le_rfl zero_lt_one
  have hodd : ∀ m, B.shift (2 * m + 1) = ofPeriodic2 α β hα hβ := fun m ↦ by
    ext n; simp only [shift_apply, hBeq, seq, ofPeriodic2_def]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]
  have heven : ∀ m, B.shift (2 * m + 2) = ofPeriodic2 β α hβ hα := fun m ↦ by
    ext n; simp only [shift_apply, hBeq, seq, ofPeriodic2_def]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]
  refine ⟨B, h0, fun m ↦ ⟨by simp [hBeq, seq, Nat.add_mod], by simp [hBeq, seq]⟩,
    greedy_eq_padZero_of_iterBetaMap_zero (fun ⟨i, hi⟩ ↦ match i, hi with
      | 0, _ => g0 | 1, _ => g1 | 2, _ => g2 | 3, _ => g3 | 4, _ => g4 | 5, _ => g5
      | _ + 6, hi => absurd hi (by simp)) r6,
    fun m ↦ by rw [hodd m, heven m]; exact greedy_alpha_beta_sqrt13 hα hβ⟩

/-- Refutation of the compiled claim `d_B(1) = 3(10)^ω` for `B = (√13, α, β, ...)`: `3(10)^ω`
has `B`-value `(29 + √13)/(9√13) > 1`, so it is neither `B.greedy 1` nor a `B`-representation of
`1`. -/
theorem sqrt13AltBase_not_greedy_3_10 {B : CantorRealBase} (h0 : B 0 = √13)
    (hm : ∀ m : ℕ, B (2 * m + 1) = (1 + √13) / 2 ∧ B (2 * m + 2) = (5 + √13) / 6) :
    B.greedy 1 ≠ ultPeriodicWord [3] [1, 0] (by simp) ∧
      1 < B.val (ultPeriodicWord [3] [1, 0] (by simp)) ∧
      ¬ B.IsRep (ultPeriodicWord [3] [1, 0] (by simp)) 1 := by
  obtain ⟨hs, hs', hsq⟩ := sqrt13_bounds
  let α := (1 + √13) / 2; let β := (5 + √13) / 6
  have hα : 1 < α := by dsimp only [α]; linarith
  have hβ : 1 < β := by dsimp only [β]; linarith
  have hsh1 : B.shift 1 = ofPeriodic2 α β hα hβ := by
    ext n; rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · simp only [shift_apply, ofPeriodic2_apply_even _ _ _ _ (by omega : (2 * m) % 2 = 0)]
      rw [show 1 + 2 * m = 2 * m + 1 by omega]; exact (hm m).1
    · simp only [shift_apply, ofPeriodic2_apply_odd _ _ _ _ (by omega : (2 * m + 1) % 2 = 1)]
      rw [show 1 + (2 * m + 1) = 2 * m + 2 by omega]; exact (hm m).2
  have hrep_per : (B.shift 1).IsRep (List.periodicWord [1, 0] (by simp)) ((√13 + 2) / 9) := by
    rw [hsh1]
    have hrep := (isAlternate_ofPeriodic2 α β hα hβ).isRep_periodicWord (w := [1, 0]) (by simp)
      (dvd_refl 2)
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at hrep
    have hfv : (ofPeriodic2 α β hα hβ).finVal [1, 0] = 1 / α := by simp [finVal_cons]
    have hpp : (ofPeriodic2 α β hα hβ).partialProd 2 = α * β := by simp
    have hab : α * β = (3 + √13) / 2 := by dsimp only [α, β]; ring_nf; rw [hsq]; ring
    have heq : (1 / α) * (α * β) / (α * β - 1) = (√13 + 2) / 9 := by
      rw [← mul_assoc, one_div_mul_cancel (by linarith), one_mul, hab]
      rw [div_eq_iff (by linarith : (3 + √13) / 2 - 1 ≠ 0)]; dsimp only [β]; ring_nf; rw [hsq]; ring
    rwa [hfv, hpp, heq] at hrep
  have hrep_w : B.IsRep (ultPeriodicWord [3] [1, 0] (by simp)) ((29 + √13) / (9 * √13)) := by
    have hpre := (B.isRep_prependWord [3] (List.periodicWord [1, 0] (by simp)) _).2 hrep_per
    have heq : B.finVal [3] + ((√13 + 2) / 9) / B.partialProd 1 = (29 + √13) / (9 * √13) := by
      rw [finVal_singleton, partialProd_one, h0]; field_simp [show √13 ≠ 0 by linarith]; ring
    rw [ultPeriodicWord_def, ← heq]; exact hpre
  have hgt1 : 1 < (29 + √13) / (9 * √13) := by rw [one_lt_div (by linarith)]; nlinarith
  have hval := hrep_w.val_eq
  refine ⟨fun h ↦ ?_, hval ▸ hgt1, fun h1 ↦ by linarith [h1.val_eq]⟩
  have := B.val_greedy zero_le_one; rw [h, hval] at this; linarith

/-! ### Example 3 (`ex:3phiphi`, `ex2:3phiphi`, Section 5): `(3, φ, φ)^ω` -/

/-- The `3`-alternate base `B = (3, φ, φ)^ω`. -/
noncomputable def base3PhiPhi : CantorRealBase :=
  ofPeriodic3 3 Real.goldenRatio Real.goldenRatio (by norm_num)
    Real.one_lt_goldenRatio Real.one_lt_goldenRatio

theorem isAlternate_base3PhiPhi : base3PhiPhi.IsAlternate 3 :=
  isAlternate_ofPeriodic3 _ _ _ _ _ _

theorem base3PhiPhi_greedy_shifts (m : ℕ) :
    (base3PhiPhi.shift (3 * m)).greedy 1 = padZero [3] ∧
      (base3PhiPhi.shift (3 * m + 1)).greedy 1 = padZero [1, 1] ∧
      (base3PhiPhi.shift (3 * m + 2)).greedy 1 = ultPeriodicWord [1] [1, 1, 0] (by simp) := by
  have h1p : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  obtain ⟨hgt5, hlt5, hsq5⟩ := sqrt5_bounds
  have hφ_gt : (8 / 5 : ℝ) < Real.goldenRatio := by change (8 / 5 : ℝ) < (1 + √5) / 2; linarith
  have hφ_lt : Real.goldenRatio < (13 / 8 : ℝ) := by change (1 + √5) / 2 < (13 / 8 : ℝ); linarith
  let B1 := ofPeriodic3 Real.goldenRatio Real.goldenRatio 3 h1p h1p (by norm_num)
  let B2 := ofPeriodic3 Real.goldenRatio 3 Real.goldenRatio h1p (by norm_num) h1p
  have hm0 : base3PhiPhi.shift (3 * m) = base3PhiPhi :=
    isAlternate_base3PhiPhi.shift_eq_self_of_dvd (dvd_mul_right 3 m)
  have hm1 : base3PhiPhi.shift (3 * m + 1) = B1 := by
    rw [← shift_shift, hm0]; exact shift_one_ofPeriodic3 _ _ _ _ _ _
  have hm2 : base3PhiPhi.shift (3 * m + 2) = B2 := by
    rw [show 3 * m + 2 = (3 * m + 1) + 1 by omega, ← shift_shift, hm1]
    exact shift_one_ofPeriodic3 _ _ _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hm0, ← shift_zero base3PhiPhi]
    exact shift_greedy_one_of_eq_natCast (n := 0) (k := 3) (by simp [base3PhiPhi])
  · rw [hm1]
    exact greedy_padZero2 B1 1 1 1 (Real.goldenRatio - 1) (by simp [B1])
      ⟨by linarith, by linarith⟩
      (by simp only [B1, ofPeriodic3_apply_one _ _ _ _ _ _ (by decide : 1 % 3 = 1)]
          rw [mul_sub, mul_one, ← sq, hsq]; ring)
  · rw [hm2]
    have ⟨g0, r1⟩ := greedy_step (B2.iterBetaMap_zero 1) 1 (Real.goldenRatio - 1)
      (by simp [B2]) (by linarith) (by linarith)
    have ⟨g1, r2⟩ := greedy_step r1 1 (3 * Real.goldenRatio - 4)
      (by simp only [B2, ofPeriodic3_apply_one _ _ _ _ _ _ (by decide : 1 % 3 = 1)]; ring)
      (by linarith) (by linarith)
    have ⟨g2, r3⟩ := greedy_step r2 1 (2 - Real.goldenRatio)
      (by simp only [B2, ofPeriodic3_apply_two _ _ _ _ _ _ (by decide : 2 % 3 = 2)]
          rw [Real.goldenRatio]; norm_num; ring_nf; rw [hsq5]; ring) (by linarith) (by linarith)
    have ⟨g3, r4⟩ := greedy_step r3 0 (Real.goldenRatio - 1)
      (by simp only [B2, ofPeriodic3_apply_zero _ _ _ _ _ _ (by decide : 3 % 3 = 0)]
          rw [Real.goldenRatio]; norm_num; ring_nf; rw [hsq5]; ring) (by linarith) (by linarith)
    exact greedy_eq_ultPeriodicWord_of_iterBetaMap_eq (by simp)
      (fun n _ ↦ (isAlternate_ofPeriodic3 _ _ _ _ _ _).apply_add_period n) (r4.trans r1.symm)
      (fun ⟨i, hi⟩ ↦ match i, hi with | 0, _ => g0 | _ + 1, hi => absurd hi (by simp))
      (fun ⟨j, hj⟩ ↦ match j, hj with
        | 0, _ => g1 | 1, _ => g2 | 2, _ => g3 | _ + 3, hj => absurd hj (by simp))

theorem base3PhiPhi_quasiGreedyOne_shifts (m : ℕ) :
    (base3PhiPhi.shift (3 * m + 2)).quasiGreedyOne =
        ultPeriodicWord [1] [1, 1, 0] (by simp) ∧
      (base3PhiPhi.shift (3 * m)).quasiGreedyOne = List.periodicWord [2, 1, 0] (by simp) ∧
      (base3PhiPhi.shift (3 * m + 1)).quasiGreedyOne = List.periodicWord [1, 0, 2] (by simp) := by
  have hg := base3PhiPhi_greedy_shifts m
  have h2 : (base3PhiPhi.shift (3 * m + 2)).quasiGreedyOne =
      ultPeriodicWord [1] [1, 1, 0] (by simp) := by
    rw [quasiGreedyOne_eq_greedy_of_isInfiniteWord _
      (hg.2.2 ▸ (isInfiniteWord_ultPeriodicWord_iff (by simp)).2 ⟨1, by simp, Nat.zero_lt_one⟩),
      hg.2.2]
  have h01 : ∀ k, (base3PhiPhi.shift (3 * k)).quasiGreedyOne 0 = 2 ∧
      ∀ r, (base3PhiPhi.shift (3 * k)).quasiGreedyOne (r + 1) =
        (base3PhiPhi.shift (3 * k + 1)).quasiGreedyOne r := fun k ↦ by
    simpa [shift_shift] using
      quasiGreedyOne_of_greedy_eq_padZero_singleton (base3PhiPhi_greedy_shifts k).1 (by norm_num)
  have h10 : ∀ k, (base3PhiPhi.shift (3 * k + 1)).quasiGreedyOne 0 = 1 ∧
      (base3PhiPhi.shift (3 * k + 1)).quasiGreedyOne 1 = 0 ∧
      ∀ r, (base3PhiPhi.shift (3 * k + 1)).quasiGreedyOne (r + 2) =
        (base3PhiPhi.shift (3 * (k + 1))).quasiGreedyOne r := fun k ↦ by
    have hfin : IsFiniteWord ((base3PhiPhi.shift (3 * k + 1)).greedy 1) :=
      (base3PhiPhi_greedy_shifts k).2.1 ▸ isFiniteWord_padZero [1, 1]
    have hlen : finiteLen ((base3PhiPhi.shift (3 * k + 1)).greedy 1) = 2 := by
      rw [(base3PhiPhi_greedy_shifts k).2.1]
      exact finiteLen_padZero_of_last_pos (by simp) (by norm_num)
    refine ⟨?_, ?_, fun r ↦ ?_⟩
    · have hq := quasiGreedyOne_apply_lt_sub_one hfin (k := 0) (by omega)
      rwa [(base3PhiPhi_greedy_shifts k).2.1, padZero_apply_of_lt (by simp)] at hq
    · have hq := quasiGreedyOne_apply_sub_one hfin; rw [hlen] at hq
      simpa [(base3PhiPhi_greedy_shifts k).2.1] using hq
    · have hq := quasiGreedyOne_apply_of_le hfin (k := r + 2) (by omega)
      rwa [hlen, Nat.add_sub_cancel, shift_shift, show 3 * k + 1 + 2 = 3 * (k + 1) by omega] at hq
  have hmod0 : ∀ n k, (base3PhiPhi.shift (3 * k)).quasiGreedyOne n =
      List.periodicWord [2, 1, 0] (by simp) n := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro k; rw [List.periodicWord_def]
      rcases lt_or_ge n 3 with hn | hn
      · interval_cases n
        · exact (h01 k).1
        · rw [(h01 k).2 0, (h10 k).1]; rfl
        · rw [(h01 k).2 1, (h10 k).2.1]; rfl
      · obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
        rw [show r + 3 = r + 2 + 1 by omega, (h01 k).2, (h10 k).2.2, ih r (by omega),
          List.periodicWord_def]
        congr 1; simp only [List.length_cons, List.length_nil]; omega
  refine ⟨h2, funext fun n ↦ hmod0 n m, funext fun n ↦ ?_⟩
  rw [List.periodicWord_def]
  cases n with
  | zero => exact (h10 m).1
  | succ n =>
    cases n with
    | zero => exact (h10 m).2.1
    | succ r =>
      rw [(h10 m).2.2 r, hmod0 r (m + 1), List.periodicWord_def]
      simp only [List.length_cons, List.length_nil]
      rcases (by omega : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2) with h | h | h
      · have h2 : (r + 2) % 3 = 2 := by omega
        simp [h, h2]
      · have h2 : (r + 2) % 3 = 0 := by omega
        simp [h, h2]
      · have h2 : (r + 2) % 3 = 1 := by omega
        simp [h, h2]

theorem word210110_eq_greedy_base3PhiPhi :
    let a := ultPeriodicWord [2, 1, 0] [1, 1, 0] (by simp)
    let x := (19 + 9 * √5) / (3 * (7 + 3 * √5))
    x ∈ Set.Ioo (0 : ℝ) 1 ∧ a ∈ base3PhiPhi.greedyExpansions ∧ a = base3PhiPhi.greedy x := by
  intro a x; obtain ⟨hgt5, hlt5, hsq⟩ := sqrt5_bounds
  have hx0 : 0 < x := by dsimp only [x]; exact div_pos (by linarith) (by linarith)
  have hx1 : x < 1 := by dsimp only [x]; rw [div_lt_one (by linarith)]; linarith
  have ha_ge : ∀ n ≥ 3, a n = [1, 1, 0][n % 3]'(Nat.mod_lt n (by decide)) := fun n hn ↦ by
    rw [show a = ultPeriodicWord [2, 1, 0] [1, 1, 0] (by simp) from rfl, ultPeriodicWord_def,
      PiNat.prependWord_apply_of_le (by simpa using hn), List.periodicWord_def]
    congr 1; simp only [List.length_cons, List.length_nil]; omega
  have ha0 : a 0 = 2 := by simp [a]
  have ha1 : a 1 = 1 := by simp [a]
  have ha2 : a 2 = 0 := by simp [a]
  have hadm : a ∈ base3PhiPhi.greedyExpansions := by
    rw [base3PhiPhi.mem_greedyExpansions_iff_forall_shift_lt_quasiGreedyOne]
    intro n; have hq := base3PhiPhi_quasiGreedyOne_shifts 0
    simp only [Nat.mul_zero, Nat.zero_add] at hq
    rw [isAlternate_base3PhiPhi.shift_mod n]
    have hm : n % 3 < 3 := Nat.mod_lt n (by norm_num)
    interval_cases hr : n % 3
    · rw [hq.2.1]
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hpos
      · exact toLex_lt_iff.2 ⟨3, fun j hj ↦ by
            interval_cases j <;> simp [ha0, ha1, ha2],
          by simp [ha_ge 3 le_rfl, List.periodicWord_def]⟩
      · exact toLex_lt_iff.2 ⟨0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
          by simp [ha_ge n (by omega), hr]⟩
    · rw [hq.2.2]; refine toLex_lt_iff.2 ⟨2, fun j hj ↦ ?_, ?_⟩
      · interval_cases j
        · simp only [SymbolicDynamics.FullShift.shift_apply, Nat.add_zero, List.periodicWord_def]
          rcases eq_or_lt_of_le (by omega : 1 ≤ n) with rfl | hgt1
          · simp [ha1]
          · simp [ha_ge n (by omega), hr]
        · simp only [SymbolicDynamics.FullShift.shift_apply, List.periodicWord_def]
          rcases eq_or_lt_of_le (by omega : 1 ≤ n) with rfl | hgt1
          · simp [ha2]
          · simp [ha_ge (n + 1) (by omega), show (n + 1) % 3 = 2 by omega]
      · simp [ha_ge (n + 2) (by omega), show (n + 2) % 3 = 0 by omega]
    · rw [hq.1]; refine toLex_lt_iff.2 ⟨0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _), ?_⟩
      have hq0 : ultPeriodicWord [1] [1, 1, 0] (by simp) 0 = 1 := by simp
      simp only [SymbolicDynamics.FullShift.shift_apply, Nat.add_zero, hq0]
      rcases eq_or_lt_of_le (by omega : 2 ≤ n) with rfl | hgt2
      · simp [ha2]
      · simp [ha_ge n (by omega), hr]
  have hrep : base3PhiPhi.IsRep a x := by
    refine isRep_ultPeriodicWord isAlternate_base3PhiPhi (u := [2, 1, 0]) (w := [1, 1, 0])
      (by simp) (dvd_refl 3) ?_
    have hsh3 : base3PhiPhi.shift 3 = base3PhiPhi :=
      isAlternate_base3PhiPhi.shift_eq_self_of_dvd (dvd_refl 3)
    have hp3 : base3PhiPhi.partialProd 3 = 3 * Real.goldenRatio ^ 2 := by
      simp [base3PhiPhi]; ring_nf; rw [hsq]; ring
    have hfv210 : base3PhiPhi.finVal [2, 1, 0] = 2 / 3 + 1 / (3 * Real.goldenRatio) := by
      simp [finVal_cons, shift_one_ofPeriodic3, base3PhiPhi]; ring
    have hfv110 : base3PhiPhi.finVal [1, 1, 0] = 1 / 3 + 1 / (3 * Real.goldenRatio) := by
      simp [finVal_cons, shift_one_ofPeriodic3, base3PhiPhi]; ring
    have hl1 : ([2, 1, 0] : List ℕ).length = 3 := rfl
    have hl2 : ([1, 1, 0] : List ℕ).length = 3 := rfl
    rw [hl1, hl2, hsh3, hp3, hfv210, hfv110]
    have hinv : 1 / (3 * Real.goldenRatio) = (√5 - 1) / 6 := by
      rw [Real.goldenRatio, div_eq_div_iff (by linarith) (by norm_num)]
      ring_nf; rw [hsq]; ring
    have hsq' : 3 * Real.goldenRatio ^ 2 = 3 * ((3 + √5) / 2) := by
      rw [Real.goldenRatio_sq, Real.goldenRatio]; ring
    have hden : 7 + 3 * √5 ≠ 0 := by linarith
    have hne : (3 * ((3 + √5) / 2) : ℝ) ≠ 0 := by linarith
    rw [hinv, hsq', show 3 * ((3 + √5) / 2) - 1 = (7 + 3 * √5) / 2 by ring]
    dsimp only [x]
    rw [show (1 / 3 + (√5 - 1) / 6) * (3 * ((3 + √5) / 2)) / ((7 + 3 * √5) / 2) /
        (3 * ((3 + √5) / 2)) = (1 + √5) / (3 * (7 + 3 * √5)) by
      field_simp [hne, hden]; ring]
    field_simp [hden]; ring_nf; rw [hsq]; ring
  refine ⟨⟨hx0, hx1⟩, hadm, ?_⟩
  obtain ⟨y, hy, hy_eq⟩ := mem_greedyExpansions_iff_exists.1 hadm
  rw [← hy_eq] at hrep
  have hyx : y = x := by rw [← base3PhiPhi.val_greedy hy.1, hrep.val_eq]
  rw [← hyx, hy_eq]

/-! ### Example 4 (Section 4): integer-entry alternate bases -/

theorem shift_greedy_one_of_alternate_natCast {β : CantorRealBase} {p : ℕ}
    (c : Fin p → ℕ) (hc : ∀ i : Fin p, β i.1 = (c i : ℝ)) (i : Fin p) :
    (β.shift i.1).greedy 1 = padZero [c i] :=
  shift_greedy_one_of_eq_natCast (hc i)

theorem shift_quasiGreedyOne_apply_of_alternate_natCast {β : CantorRealBase} {p : ℕ}
    (hβ : β.IsAlternate p) (c : Fin p → ℕ) (hc : ∀ i : Fin p, β i.1 = (c i : ℝ))
    (i : Fin p) (n : ℕ) :
    (β.shift i.1).quasiGreedyOne n = c ⟨(i.1 + n) % p, Nat.mod_lt _ hβ.pos⟩ - 1 := by
  have hcpos : ∀ j : Fin p, 0 < c j := fun j ↦ by
    have h1 : (1 : ℝ) < (c j : ℝ) := by rw [← hc j]; exact β.one_lt j.1
    exact lt_trans Nat.zero_lt_one (by exact_mod_cast h1)
  induction n generalizing i with
  | zero =>
    have h0 := (quasiGreedyOne_of_greedy_eq_padZero_singleton
      (shift_greedy_one_of_alternate_natCast c hc i) (hcpos i)).1
    have hfin : (⟨(i.1 + 0) % p, Nat.mod_lt _ hβ.pos⟩ : Fin p) = i :=
      Fin.ext (by simp [Nat.mod_eq_of_lt i.2])
    rw [hfin]; exact h0
  | succ n ih =>
    have h1 := (quasiGreedyOne_of_greedy_eq_padZero_singleton
      (shift_greedy_one_of_alternate_natCast c hc i) (hcpos i)).2 n
    have hsh : (β.shift i.1).shift 1 = β.shift ((i.1 + 1) % p) := by
      rw [shift_shift]; exact hβ.shift_mod (i.1 + 1)
    rw [h1, hsh, ih ⟨(i.1 + 1) % p, Nat.mod_lt _ hβ.pos⟩]
    congr 2; ext; simp [Nat.mod_add_mod, show i.1 + 1 + n = i.1 + (n + 1) by omega]

theorem shift_quasiGreedyOne_eq_periodicWord_of_alternate_natCast {β : CantorRealBase} {p : ℕ}
    (hβ : β.IsAlternate p) (c : Fin p → ℕ) (hc : ∀ i : Fin p, β i.1 = (c i : ℝ))
    (i : Fin p) :
    (β.shift i.1).quasiGreedyOne =
      List.periodicWord
        (List.ofFn fun j : Fin p ↦ c ⟨(i.1 + j.1) % p, Nat.mod_lt _ hβ.pos⟩ - 1)
        (List.ne_nil_of_length_pos (by simp [hβ.pos])) := by
  ext n; rw [shift_quasiGreedyOne_apply_of_alternate_natCast hβ c hc, List.periodicWord_def]
  simp only [List.getElem_ofFn, List.length_ofFn]
  congr 2; ext; simp [Nat.add_mod_mod]

theorem exists_alternate_natCast_greedy_quasiGreedy {p : ℕ} (hp : 0 < p) (c : Fin p → ℕ)
    (hc : ∀ i : Fin p, 2 ≤ c i) :
    ∃ β : CantorRealBase, β.IsAlternate p ∧ (∀ i : Fin p, β i.1 = (c i : ℝ)) ∧
      (∀ i : Fin p, (β.shift i.1).greedy 1 = padZero [c i]) ∧
      (∀ i : Fin p, (β.shift i.1).quasiGreedyOne =
        List.periodicWord (List.ofFn fun j : Fin p ↦ c ⟨(i.1 + j.1) % p, Nat.mod_lt _ hp⟩ - 1)
          (List.ne_nil_of_length_pos (by simp [hp]))) := by
  let seq : ℕ → ℝ := fun n ↦ (c ⟨n % p, Nat.mod_lt n hp⟩ : ℝ)
  have h1 : ∀ n, 1 < seq n := fun n ↦ by
    have h2 : 2 ≤ c ⟨n % p, Nat.mod_lt n hp⟩ := hc _
    simpa [seq] using Nat.cast_lt (α := ℝ).2 (by omega : 1 < c ⟨n % p, Nat.mod_lt n hp⟩)
  have hper : ∀ n, seq (n + p) = seq n := fun n ↦ by simp [seq, Nat.add_mod_right]
  let β := ofPeriodic seq p hp h1 hper
  have hβ : β.IsAlternate p := isAlternate_ofPeriodic seq p hp h1 hper
  have hβc : ∀ i : Fin p, β i.1 = (c i : ℝ) := fun i ↦ by simp [β, seq, Nat.mod_eq_of_lt i.2]
  exact ⟨β, hβ, hβc, fun i ↦ shift_greedy_one_of_alternate_natCast c hβc i,
    fun i ↦ shift_quasiGreedyOne_eq_periodicWord_of_alternate_natCast hβ c hβc i⟩

/-! ### Example 5 (Section 5): `((16 + 5√10)/9, 9)^ω` -/

/-- The `2`-alternate base `B = ((16 + 5√10)/9, 9)^ω`. -/
noncomputable def base16Sqrt10 : CantorRealBase :=
  ofPeriodic2 ((16 + 5 * √10) / 9) 9 (by linarith [sqrt10_bounds.1]) (by norm_num)

theorem isAlternate_base16Sqrt10 : base16Sqrt10.IsAlternate 2 :=
  isAlternate_ofPeriodic2 _ _ _ _

theorem base16Sqrt10_greedy_quasiGreedy_and_parry :
    base16Sqrt10.greedy 1 = ultPeriodicWord [3, 4] [2, 7] (by simp) ∧
      base16Sqrt10.quasiGreedyOne = base16Sqrt10.greedy 1 ∧
      (base16Sqrt10.shift 1).greedy 1 = padZero [9] ∧
      (base16Sqrt10.shift 1).quasiGreedyOne = ultPeriodicWord [8, 3, 4] [2, 7] (by simp) ∧
      ∀ m ≥ 1,
        toLex (SymbolicDynamics.FullShift.shift (2 * m)
            (ultPeriodicWord [3, 4] [2, 7] (by simp))) <
          toLex base16Sqrt10.quasiGreedyOne ∧
        toLex (SymbolicDynamics.FullShift.shift (2 * m - 1)
            (ultPeriodicWord [3, 4] [2, 7] (by simp))) <
          toLex ((base16Sqrt10.shift 1).quasiGreedyOne) := by
  obtain ⟨hgt, hlt, hsq⟩ := sqrt10_bounds
  have ⟨g0, r1⟩ := greedy_step (base16Sqrt10.iterBetaMap_zero 1) 3 ((5 * √10 - 11) / 9)
    (by simp [base16Sqrt10]; ring) (by linarith) (by linarith)
  have ⟨g1, r2⟩ := greedy_step r1 4 (5 * √10 - 15)
    (by simp [base16Sqrt10]; ring) (by linarith) (by linarith)
  have ⟨g2, r3⟩ := greedy_step r2 2 ((5 * √10 - 8) / 9)
    (by simp only [base16Sqrt10, ofPeriodic2_apply_even _ _ _ _ (by decide : 2 % 2 = 0)]
        ring_nf; rw [hsq]; ring) (by linarith) (by linarith)
  have ⟨g3, r4⟩ := greedy_step r3 7 (5 * √10 - 15)
    (by simp only [base16Sqrt10, ofPeriodic2_apply_odd _ _ _ _ (by decide : 3 % 2 = 1)]; ring)
    (by linarith) (by linarith)
  have hg0 : base16Sqrt10.greedy 1 = ultPeriodicWord [3, 4] [2, 7] (by simp) :=
    greedy_eq_ultPeriodicWord_of_iterBetaMap_eq (by simp)
      (fun n _ ↦ isAlternate_base16Sqrt10.apply_add_period n) (r4.trans r2.symm)
      (fun ⟨i, hi⟩ ↦ match i, hi with | 0, _ => g0 | 1, _ => g1 | _ + 2, hi => absurd hi (by simp))
      (fun ⟨j, hj⟩ ↦ match j, hj with | 0, _ => g2 | 1, _ => g3 | _ + 2, hj => absurd hj (by simp))
  have hqg0 : base16Sqrt10.quasiGreedyOne = base16Sqrt10.greedy 1 :=
    quasiGreedyOne_eq_greedy_of_isInfiniteWord _
      (hg0 ▸ (isInfiniteWord_ultPeriodicWord_iff (by simp)).2 ⟨2, by simp, by norm_num⟩)
  have hg1 : (base16Sqrt10.shift 1).greedy 1 = padZero [9] :=
    shift_greedy_one_of_eq_natCast (β := base16Sqrt10) (n := 1) (k := 9) (by simp [base16Sqrt10])
  have hqg1 : (base16Sqrt10.shift 1).quasiGreedyOne =
      ultPeriodicWord [8, 3, 4] [2, 7] (by simp) := by
    have h01 := quasiGreedyOne_of_greedy_eq_padZero_singleton hg1 (by norm_num)
    have hsh2 : (base16Sqrt10.shift 1).shift 1 = base16Sqrt10 := by
      rw [shift_shift]; exact isAlternate_base16Sqrt10.shift_eq_self_of_dvd (dvd_refl 2)
    ext n; cases n with
    | zero => rw [h01.1]; simp
    | succ k =>
      have hk := h01.2 k
      rw [hsh2] at hk
      rw [hk, hqg0, hg0]
      rcases lt_or_ge k 2 with hk2 | hk2
      · interval_cases k <;> simp
      · rw [ultPeriodicWord_def, PiNat.prependWord_apply_of_le (by simp; omega),
          ultPeriodicWord_def, PiNat.prependWord_apply_of_le (by simp; omega),
          List.periodicWord_def, List.periodicWord_def]
        congr 1
  have ha_ge : ∀ k ≥ 2, ultPeriodicWord [3, 4] [2, 7] (by simp) k =
      [2, 7][k % 2]'(Nat.mod_lt _ (by decide)) := fun k hk ↦ by
    rw [ultPeriodicWord_def, PiNat.prependWord_apply_of_le (by simp; omega), List.periodicWord_def]
    congr 1; simp only [List.length_cons, List.length_nil]
    rw [show (k - 2) % 2 = k % 2 by omega]
  have hq0_0 : base16Sqrt10.quasiGreedyOne 0 = 3 := by rw [hqg0, hg0]; simp
  have hq1_0 : (base16Sqrt10.shift 1).quasiGreedyOne 0 = 8 := by rw [hqg1]; simp
  refine ⟨hg0, hqg0, hg1, hqg1, fun m hm ↦ ⟨?_, ?_⟩⟩
  · refine toLex_lt_iff.2 ⟨0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _), ?_⟩
    rw [SymbolicDynamics.FullShift.shift_apply, Nat.add_zero, hq0_0, ha_ge (2 * m) (by omega)]
    simp [show (2 * m) % 2 = 0 by omega]
  · refine toLex_lt_iff.2 ⟨0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _), ?_⟩
    rw [SymbolicDynamics.FullShift.shift_apply, Nat.add_zero, hq1_0]
    rcases eq_or_lt_of_le hm with rfl | hm2
    · simp
    · rw [ha_ge (2 * m - 1) (by omega)]; simp [show (2 * m - 1) % 2 = 1 by omega]

/-! ### Example 6 (Section 7.2, `ex:110`): Non-uniqueness and non-combinatoriality -/

theorem nonUnique_210_bases :
    let a := ultPeriodicWord [2] [1, 0] (by simp)
    let α := ofPeriodic2 (1 + Real.goldenRatio) 2 (by linarith [Real.one_lt_goldenRatio])
      (by norm_num)
    let β := ofPeriodic2 (31 / 10 : ℝ) (420 / 341 : ℝ) (by norm_num) (by norm_num)
    α.IsRep a 1 ∧ β.IsRep a 1 ∧ α.greedy 1 = a ∧ β.greedy 1 ≠ a := by
  intro a α β
  obtain ⟨hgt5, hlt5, hsq5⟩ := sqrt5_bounds; have hsq := Real.goldenRatio_sq
  have hφ_gt : (8 / 5 : ℝ) < Real.goldenRatio := by change (8 / 5 : ℝ) < (1 + √5) / 2; linarith
  have hφ_lt : Real.goldenRatio < (13 / 8 : ℝ) := by change (1 + √5) / 2 < (13 / 8 : ℝ); linarith
  have hα_greedy : α.greedy 1 = a := greedy_ultPeriodic12 α 1 2 1 0
    (Real.goldenRatio - 1) (2 * Real.goldenRatio - 3)
    (fun n _ ↦ (isAlternate_ofPeriodic2 _ _ _ _).apply_add_period n)
    (by simp [α]; ring) ⟨by linarith, by linarith⟩
    (by simp [α]; ring) ⟨by linarith, by linarith⟩
    (by simp only [α, ofPeriodic2_apply_even _ _ _ _ (by decide : 2 % 2 = 0)]
        rw [Real.goldenRatio]; norm_num; ring_nf; rw [hsq5]; ring)
  have hβ_rep : β.IsRep a 1 := by
    refine isRep_ultPeriodicWord_one (isAlternate_ofPeriodic2 _ _ _ _) (by simp) (dvd_refl 2) ?_
    rw [List.length_singleton, shift_one_ofPeriodic2]
    simp [finVal_cons]; norm_num
  have hβ_ne : β.greedy 1 ≠ a := by
    intro h; have h0 := congrFun h 0
    have hg0 : β.greedy 1 0 = 3 := by
      rw [greedy_zero]; simp only [β, ofPeriodic2_apply_even _ _ _ _ (Nat.zero_mod 2), mul_one]
      exact (Nat.floor_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩
    have ha0 : a 0 = 2 := by simp [a]
    rw [hg0, ha0] at h0; omega
  exact ⟨hα_greedy ▸ α.isRep_greedy zero_le_one, hβ_rep, hα_greedy, hβ_ne⟩

private lemma greedy_one_and_isRep_10_of_eq_one {β : CantorRealBase} (hβ : β.IsAlternate 2)
    (h0 : β 0 < 2) (h1 : β 1 * (β 0 - 1) = 1) :
    β.greedy 1 = padZero [1, 1] ∧ β.IsRep (List.periodicWord [1, 0] (by simp)) 1 := by
  have h0_gt : 1 < β 0 := β.one_lt 0
  refine ⟨greedy_padZero2 β 1 1 1 (β 0 - 1) (by ring) ⟨by linarith, by linarith⟩
    (by rw [h1]; ring), ?_⟩
  have hrep := hβ.isRep_periodicWord (w := [1, 0]) (by simp) (dvd_refl 2)
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at hrep
  have hfv : β.finVal [1, 0] = 1 / β 0 := by simp [finVal_cons]
  have hpp : β.partialProd 2 = β 0 * β 1 := by simp
  have heq : (1 / β 0) * (β 0 * β 1) / (β 0 * β 1 - 1) = 1 := by
    have hsub : β 0 * β 1 - 1 = β 1 := by linarith
    rw [hsub]; field_simp [β.ne_zero 0, β.ne_zero 1]
  rwa [hfv, hpp, heq] at hrep

theorem common_greedy_and_periodic_rep_examples :
    let B₁ := ofPeriodic2 Real.goldenRatio Real.goldenRatio Real.one_lt_goldenRatio
      Real.one_lt_goldenRatio
    let B₂ := ofPeriodic2 ((5 + √13) / 6) ((1 + √13) / 2)
      (by linarith [sqrt13_bounds.1]) (by linarith [sqrt13_bounds.1])
    let B₃ := ofPeriodic2 (17 / 10 : ℝ) (10 / 7 : ℝ) (by norm_num) (by norm_num)
    let w110 := padZero [1, 1]
    let w10 := List.periodicWord [1, 0] (by simp)
    (B₁.greedy 1 = w110 ∧ B₂.greedy 1 = w110 ∧ B₃.greedy 1 = w110) ∧
    (B₁.IsRep w10 1 ∧ B₂.IsRep w10 1 ∧ B₃.IsRep w10 1) ∧
    ∀ {γ : CantorRealBase} {p : ℕ}, γ.IsAlternate p → γ.greedy 1 ≠ w10 := by
  intro B₁ B₂ B₃ w110 w10
  have h1 := greedy_one_and_isRep_10_of_eq_one (β := B₁) (isAlternate_ofPeriodic2 _ _ _ _)
    (by rw [ofPeriodic2_apply_even _ _ _ _ rfl]; exact Real.goldenRatio_lt_two)
    (by rw [ofPeriodic2_apply_odd _ _ _ _ rfl, ofPeriodic2_apply_even _ _ _ _ rfl]
        nlinarith [Real.goldenRatio_sq])
  have h2 := greedy_one_and_isRep_10_of_eq_one (β := B₂) (isAlternate_ofPeriodic2 _ _ _ _)
    (by rw [ofPeriodic2_apply_even _ _ _ _ rfl]; linarith [sqrt13_bounds.2.1])
    (by rw [ofPeriodic2_apply_odd _ _ _ _ rfl, ofPeriodic2_apply_even _ _ _ _ rfl]
        ring_nf; rw [sqrt13_bounds.2.2]; ring)
  have h3 := greedy_one_and_isRep_10_of_eq_one (β := B₃) (isAlternate_ofPeriodic2 _ _ _ _)
    (by rw [ofPeriodic2_apply_even _ _ _ _ rfl]; norm_num)
    (by rw [ofPeriodic2_apply_odd _ _ _ _ rfl, ofPeriodic2_apply_even _ _ _ _ rfl]; norm_num)
  refine ⟨⟨h1.1, h2.1, h3.1⟩, ⟨h1.2, h2.2, h3.2⟩, fun hγ heq ↦ ?_⟩
  exact hγ.not_periodic_greedy_one 2 (by norm_num)
    (heq ▸ List.periodicWord_add_length [1, 0] (by simp))

/-! ### Example 7 (Section 7.3): `(φ^2, 3 + √5)^ω` and accessible 6-state NFA -/

/-- The `2`-alternate base `B = (φ^2, 3 + √5)^ω`. -/
noncomputable def basePhi2Sqrt5 : CantorRealBase :=
  ofPeriodic2 (Real.goldenRatio ^ 2) (3 + √5)
    (by rw [Real.goldenRatio_sq]; linarith [Real.one_lt_goldenRatio])
    (by linarith [sqrt5_bounds.1])

theorem isAlternate_basePhi2Sqrt5 : basePhi2Sqrt5.IsAlternate 2 :=
  isAlternate_ofPeriodic2 _ _ _ _

theorem basePhi2Sqrt5_greedy_and_isSofic :
    basePhi2Sqrt5.greedy 1 = ultPeriodicWord [2] [3, 0] (by simp) ∧
      (basePhi2Sqrt5.shift 1).greedy 1 = ultPeriodicWord [5] [0, 3] (by simp) ∧
      basePhi2Sqrt5.betaSubshift.IsSofic ∧
      basePhi2Sqrt5.betaShiftNat.IsSofic := by
  obtain ⟨hgt5, hlt5, hsq5⟩ := sqrt5_bounds; have hsq := Real.goldenRatio_sq
  have hφ_gt : (8 / 5 : ℝ) < Real.goldenRatio := by change (8 / 5 : ℝ) < (1 + √5) / 2; linarith
  have hφ_lt : Real.goldenRatio < (13 / 8 : ℝ) := by change (1 + √5) / 2 < (13 / 8 : ℝ); linarith
  have hg0 : basePhi2Sqrt5.greedy 1 = ultPeriodicWord [2] [3, 0] (by simp) :=
    greedy_ultPeriodic12 basePhi2Sqrt5 1 2 3 0 (Real.goldenRatio - 1) (2 * Real.goldenRatio - 3)
      (fun n _ ↦ isAlternate_basePhi2Sqrt5.apply_add_period n)
      (by simp [basePhi2Sqrt5]; ring) ⟨by linarith, by linarith⟩
      (by simp only [basePhi2Sqrt5, ofPeriodic2_apply_odd _ _ _ _ (by decide : 1 % 2 = 1)]
          rw [Real.goldenRatio]; norm_num; ring_nf; rw [hsq5]; ring) ⟨by linarith, by linarith⟩
      (by simp only [basePhi2Sqrt5, ofPeriodic2_apply_even _ _ _ _ (by decide : 2 % 2 = 0)]
          rw [Real.goldenRatio]; norm_num; ring_nf; rw [hsq5]; ring)
  have hg1 : (basePhi2Sqrt5.shift 1).greedy 1 = ultPeriodicWord [5] [0, 3] (by simp) :=
    greedy_ultPeriodic12 (basePhi2Sqrt5.shift 1) 1 5 0 3
      (2 * Real.goldenRatio - 3) (Real.goldenRatio - 1)
      (fun n _ ↦ (isAlternate_basePhi2Sqrt5.shift_isAlternate 1).apply_add_period n)
      (by simp only [basePhi2Sqrt5, shift_apply,
            ofPeriodic2_apply_odd _ _ _ _ (by decide : (1 + 0) % 2 = 1), mul_one]
          rw [Real.goldenRatio]; norm_num; ring) ⟨by linarith, by linarith⟩
      (by simp only [basePhi2Sqrt5, shift_apply,
            ofPeriodic2_apply_even _ _ _ _ (by decide : (1 + 1) % 2 = 0)]
          rw [Real.goldenRatio]; norm_num; ring_nf; rw [hsq5]; ring) ⟨by linarith, by linarith⟩
      (by simp only [basePhi2Sqrt5, shift_apply,
            ofPeriodic2_apply_odd _ _ _ _ (by decide : (1 + 2) % 2 = 1)]
          rw [Real.goldenRatio]; norm_num; ring_nf; rw [hsq5]; ring)
  have hper : ∀ i < 2, SymbolicDynamics.FullShift.IsEventuallyPeriodic
      ((basePhi2Sqrt5.shift i).quasiGreedyOne) := by
    intro i hi; interval_cases i
    · rw [shift_zero, quasiGreedyOne_eq_greedy_of_isInfiniteWord _
          (hg0 ▸ (isInfiniteWord_ultPeriodicWord_iff (by simp)).2 ⟨3, by simp, by norm_num⟩), hg0]
      exact isEventuallyPeriodic_ultPeriodicWord _ _ _
    · rw [quasiGreedyOne_eq_greedy_of_isInfiniteWord _
          (hg1 ▸ (isInfiniteWord_ultPeriodicWord_iff (by simp)).2 ⟨3, by simp, by norm_num⟩), hg1]
      exact isEventuallyPeriodic_ultPeriodicWord _ _ _
  exact ⟨hg0, hg1, isAlternate_basePhi2Sqrt5.isSofic_of_forall_isEventuallyPeriodic hper,
    isAlternate_basePhi2Sqrt5.isSofic_betaShiftNat_of_forall_isEventuallyPeriodic hper⟩

/-- The 6-state accessible NFA of Figure `fig:Automaton-230-503-accessible` for
`B = (φ^2, 3 + √5)^ω`, with states `0..5` corresponding to
`q_{0,0,0}, q_{0,0,2}, q_{0,1,1}, q_{1,0,1}, q_{1,1,0}, q_{1,1,2}` and initial states `{0, 4}`. -/
def accessibleNFA230503 : NFA basePhi2Sqrt5.Alphabet (Fin 6) where
  step q a := match q with
    | 0 => {q' | (a.1 = 2 ∧ q' = 2) ∨ (a.1 < 2 ∧ q' = 4)}
    | 1 => {q' | a.1 = 0 ∧ q' = 2}
    | 2 => {q' | (a.1 = 3 ∧ q' = 1) ∨ (a.1 < 3 ∧ q' = 0)}
    | 3 => {q' | a.1 = 0 ∧ q' = 5}
    | 4 => {q' | (a.1 = 5 ∧ q' = 3) ∨ (a.1 < 5 ∧ q' = 0)}
    | 5 => {q' | (a.1 = 3 ∧ q' = 3) ∨ (a.1 < 3 ∧ q' = 0)}
  start := {0, 4}
  accept := Set.univ

private def accessibleEmb : Fin 6 → AltState 2 (fun _ ↦ 1) (fun _ ↦ 2)
  | 0 => ⟨(0, 0, 0), by decide⟩
  | 1 => ⟨(0, 0, 2), by decide⟩
  | 2 => ⟨(0, 1, 1), by decide⟩
  | 3 => ⟨(1, 0, 1), by decide⟩
  | 4 => ⟨(1, 1, 0), by decide⟩
  | 5 => ⟨(1, 1, 2), by decide⟩

private lemma advanceIdx_1_2_values :
    advanceIdx 1 2 0 = 1 ∧ advanceIdx 1 2 1 = 2 ∧ advanceIdx 1 2 2 = 1 := by
  have step_eq : ∀ k < 3, ultPeriodicWord [0] [1, 2] (by simp) (advanceIdx 1 2 k) =
      ultPeriodicWord [0] [1, 2] (by simp) (k + 1) := fun k hk ↦
    ultPeriodicWord_iterate_advanceIdx (u := [0]) (by simp) 1 k (by simpa using hk)
  have hlt : ∀ k < 3, advanceIdx 1 2 k < 3 := fun k hk ↦ advanceIdx_lt (by norm_num) hk
  have val0 : ultPeriodicWord [0] [1, 2] (by simp) 0 = 0 := by simp
  have val1 : ultPeriodicWord [0] [1, 2] (by simp) 1 = 1 := by
    rw [ultPeriodicWord_def, PiNat.prependWord_apply_of_le (by simp)]; simp
  have val2 : ultPeriodicWord [0] [1, 2] (by simp) 2 = 2 := by
    rw [ultPeriodicWord_def, PiNat.prependWord_apply_of_le (by simp)]; simp
  have val3 : ultPeriodicWord [0] [1, 2] (by simp) 3 = 1 := by
    rw [ultPeriodicWord_def, PiNat.prependWord_apply_of_le (by simp)]; simp [List.periodicWord_def]
  have dec : ∀ x < 3, ∀ d, ultPeriodicWord [0] [1, 2] (by simp) x = d →
      (d = 1 ∨ d = 2) → x = d := by
    intro x hx d h hd; interval_cases x
    · rw [val0] at h; omega
    · rw [val1] at h; exact h
    · rw [val2] at h; exact h
  exact ⟨dec _ (hlt 0 (by decide)) 1 ((step_eq 0 (by decide)).trans val1) (Or.inl rfl),
    dec _ (hlt 1 (by decide)) 2 ((step_eq 1 (by decide)).trans val2) (Or.inr rfl),
    dec _ (hlt 2 (by decide)) 1 ((step_eq 2 (by decide)).trans val3) (Or.inl rfl)⟩

/-- The 6-state accessible NFA `accessibleNFA230503` recognizes the prefix/factor language
`Fac(Σ_B)` of the `β`-shift for `B = (φ^2, 3 + √5)^ω`. -/
theorem accepts_accessibleNFA230503_eq :
    accessibleNFA230503.accepts =
      SymbolicDynamics.FullShift.prefixLanguage
        (basePhi2Sqrt5.betaSubshift : Set (ℕ → basePhi2Sqrt5.Alphabet)) := by
  have hn : ∀ i : Fin 2, 0 < (fun _ : Fin 2 ↦ 2) i := fun _ ↦ by norm_num
  let u : Fin 2 → List ℕ | 0 => [2] | 1 => [5]
  let w : Fin 2 → List ℕ | 0 => [3, 0] | 1 => [0, 3]
  have hw : ∀ i, w i ≠ [] := fun i ↦ by fin_cases i <;> simp [w]
  have hum : ∀ i, (u i).length = (fun _ : Fin 2 ↦ 1) i := fun i ↦ by fin_cases i <;> rfl
  have hwn : ∀ i, (w i).length = (fun _ : Fin 2 ↦ 2) i := fun i ↦ by fin_cases i <;> rfl
  have hdata := basePhi2Sqrt5_greedy_and_isSofic
  have hqg0 : basePhi2Sqrt5.quasiGreedyOne = ultPeriodicWord [2] [3, 0] (by simp) := by
    rw [quasiGreedyOne_eq_greedy_of_isInfiniteWord _
      (hdata.1 ▸ (isInfiniteWord_ultPeriodicWord_iff (by simp)).2 ⟨3, by simp, by norm_num⟩),
      hdata.1]
  have hqg1 : (basePhi2Sqrt5.shift 1).quasiGreedyOne = ultPeriodicWord [5] [0, 3] (by simp) := by
    rw [quasiGreedyOne_eq_greedy_of_isInfiniteWord _
      (hdata.2.1 ▸ (isInfiniteWord_ultPeriodicWord_iff (by simp)).2 ⟨3, by simp, by norm_num⟩),
      hdata.2.1]
  have hqg : ∀ i : Fin 2,
      (basePhi2Sqrt5.shift i.1).quasiGreedyOne = ultPeriodicWord (u i) (w i) (hw i) := fun i ↦ by
    fin_cases i
    · simpa [u, w] using hqg0
    · simpa [u, w] using hqg1
  let M₂ := altNFA basePhi2Sqrt5 2 isAlternate_basePhi2Sqrt5.pos (fun _ ↦ 1) (fun _ ↦ 2) hn
  have hstart : M₂.start = accessibleEmb '' accessibleNFA230503.start := by
    ext q; simp only [M₂, mem_altNFA_start_iff, Set.mem_image, accessibleNFA230503,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hij, hk0⟩; rcases q with ⟨⟨i, j, k⟩, hk⟩
      fin_cases i <;> fin_cases j <;> simp_all only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
        one_ne_zero, zero_ne_one]
      · exact ⟨0, Or.inl rfl, Subtype.ext (by simp [accessibleEmb])⟩
      · exact ⟨4, Or.inr rfl, Subtype.ext (by simp [accessibleEmb])⟩
    · rintro ⟨q0, rfl | rfl, rfl⟩ <;> simp [accessibleEmb]
  have hadv := advanceIdx_1_2_values
  have ht00 : (basePhi2Sqrt5.shift 0).quasiGreedyOne 0 = 2 := by rw [shift_zero, hqg0]; simp
  have ht01 : (basePhi2Sqrt5.shift 0).quasiGreedyOne 1 = 3 := by
    rw [shift_zero, hqg0, ultPeriodicWord_def, PiNat.prependWord_apply_of_le (by simp)]; simp
  have ht02 : (basePhi2Sqrt5.shift 0).quasiGreedyOne 2 = 0 := by
    rw [shift_zero, hqg0, ultPeriodicWord_def, PiNat.prependWord_apply_of_le (by simp)]; simp
  have ht10 : (basePhi2Sqrt5.shift 1).quasiGreedyOne 0 = 5 := by rw [hqg1]; simp
  have ht11 : (basePhi2Sqrt5.shift 1).quasiGreedyOne 1 = 0 := by
    rw [hqg1, ultPeriodicWord_def, PiNat.prependWord_apply_of_le (by simp)]; simp
  have ht12 : (basePhi2Sqrt5.shift 1).quasiGreedyOne 2 = 3 := by
    rw [hqg1, ultPeriodicWord_def, PiNat.prependWord_apply_of_le (by simp)]; simp
  have hs0 : altStartState (m := fun _ ↦ 1) (n := fun _ ↦ 2) hn 0 = accessibleEmb 0 :=
    Subtype.ext (by rw [val_altStartState]; rfl)
  have hs1 : altStartState (m := fun _ ↦ 1) (n := fun _ ↦ 2) hn 1 = accessibleEmb 4 :=
    Subtype.ext (by rw [val_altStartState]; rfl)
  have hj01 : (⟨(0 + 1) % 2, Nat.mod_lt _ isAlternate_basePhi2Sqrt5.pos⟩ : Fin 2) = 1 := rfl
  have hj10 : (⟨(1 + 1) % 2, Nat.mod_lt _ isAlternate_basePhi2Sqrt5.pos⟩ : Fin 2) = 0 := rfl
  have two_branch : ∀ {a : basePhi2Sqrt5.Alphabet} {t : ℕ} {v₂ : Fin 2 × Fin 2 × ℕ}
      {q₂ : AltState 2 (fun _ ↦ 1) (fun _ ↦ 2)} (k₁ k₂ : Fin 6), (accessibleEmb k₁).1 = v₂ →
      (((a.1 = t ∧ q₂.1 = v₂) ∨ (a.1 < t ∧ q₂ = accessibleEmb k₂)) ↔
        ∃ q₁', ((a.1 = t ∧ q₁' = k₁) ∨ (a.1 < t ∧ q₁' = k₂)) ∧ q₂ = accessibleEmb q₁') := by
    intro a t v₂ q₂ k₁ k₂ hk₁
    refine ⟨fun h ↦ h.elim (fun ⟨ha, hq⟩ ↦ ⟨k₁, Or.inl ⟨ha, rfl⟩, Subtype.ext (hq.trans hk₁.symm)⟩)
      (fun ⟨ha, hq⟩ ↦ ⟨k₂, Or.inr ⟨ha, rfl⟩, hq⟩),
      fun ⟨_, h, hq⟩ ↦ h.elim (fun ⟨ha, hk⟩ ↦ Or.inl ⟨ha, by subst hq hk; exact hk₁⟩)
        (fun ⟨ha, hk⟩ ↦ Or.inr ⟨ha, by subst hq hk; rfl⟩)⟩
  have zero_branch : ∀ {a : basePhi2Sqrt5.Alphabet} {v₂ : Fin 2 × Fin 2 × ℕ}
      {q₂ s : AltState 2 (fun _ ↦ 1) (fun _ ↦ 2)} (k₁ : Fin 6), (accessibleEmb k₁).1 = v₂ →
      (((a.1 = 0 ∧ q₂.1 = v₂) ∨ (a.1 < 0 ∧ q₂ = s)) ↔
        ∃ q₁', (a.1 = 0 ∧ q₁' = k₁) ∧ q₂ = accessibleEmb q₁') := by
    intro a v₂ q₂ s k₁ hk₁
    refine ⟨fun h ↦ h.elim (fun ⟨ha, hq⟩ ↦ ⟨k₁, ⟨ha, rfl⟩, Subtype.ext (hq.trans hk₁.symm)⟩)
      (fun ⟨ha, _⟩ ↦ by omega),
      fun ⟨_, ⟨ha, hk⟩, hq⟩ ↦ Or.inl ⟨ha, by subst hq hk; exact hk₁⟩⟩
  have hstep : ∀ (q₁ : Fin 6) (a : basePhi2Sqrt5.Alphabet)
      (q₂ : AltState 2 (fun _ ↦ 1) (fun _ ↦ 2)),
      q₂ ∈ M₂.step (accessibleEmb q₁) a ↔
        ∃ q₁' ∈ accessibleNFA230503.step q₁ a, q₂ = accessibleEmb q₁' := by
    intro q₁ a q₂; rw [mem_altNFA_step_iff]
    fin_cases q₁ <;> dsimp only [accessibleEmb, accessibleNFA230503]
    · simp only [Fin.val_zero, ht00, hadv.1, hj01, hs1]; exact two_branch 2 4 rfl
    · simp only [Fin.val_zero, ht02, hadv.2.2, hj01]; exact zero_branch 2 rfl
    · simp only [Fin.val_zero, Fin.val_one, ht01, hadv.2.1, hj10, hs0]; exact two_branch 1 0 rfl
    · simp only [Fin.val_one, Fin.val_zero, ht11, hadv.2.1, hj01]; exact zero_branch 5 rfl
    · simp only [Fin.val_one, ht10, hadv.1, hj10, hs0]; exact two_branch 3 0 rfl
    · simp only [Fin.val_one, ht12, hadv.2.2, hj10, hs0]; exact two_branch 3 0 rfl
  have heval : ∀ (v : List basePhi2Sqrt5.Alphabet) (S : Set (Fin 6)),
      M₂.evalFrom (accessibleEmb '' S) v = accessibleEmb '' (accessibleNFA230503.evalFrom S v) := by
    intro v; induction v with
    | nil => intro S; simp
    | cons a rest ih =>
      intro S; rw [NFA.evalFrom_cons, NFA.evalFrom_cons]
      have hss : M₂.stepSet (accessibleEmb '' S) a =
          accessibleEmb '' (accessibleNFA230503.stepSet S a) := by
        ext q₂; simp only [NFA.mem_stepSet, Set.mem_image]
        exact ⟨fun ⟨_, ⟨q₁, hq₁, rfl⟩, hq₂⟩ ↦
            let ⟨q₁', h1, h2⟩ := (hstep q₁ a q₂).1 hq₂; ⟨q₁', ⟨q₁, hq₁, h1⟩, h2.symm⟩,
          fun ⟨q₁', ⟨q₁, hq₁, h1⟩, h2⟩ ↦
            ⟨accessibleEmb q₁, ⟨q₁, hq₁, rfl⟩, (hstep q₁ a q₂).2 ⟨q₁', h1, h2.symm⟩⟩⟩
      rw [hss, ih]
  rw [← accepts_altNFA_eq isAlternate_basePhi2Sqrt5 hn hw hum hwn hqg]
  ext v; change v ∈ accessibleNFA230503.accepts ↔ v ∈ M₂.accepts
  rw [NFA.mem_accepts, NFA.mem_accepts, hstart, heval]
  simp only [accessibleNFA230503, M₂, mem_altNFA_accept, Set.mem_image, Set.mem_univ, true_and]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨accessibleEmb q, q, hq, rfl⟩, fun ⟨_, q, hq, _⟩ ↦ ⟨q, hq⟩⟩

end CantorRealBase

end Papers.arxiv_2102_07722
