module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph L. Childress, "Recursive Prime
   Factorizations: Dyck Words as Numbers", arXiv:2102.02777 (v4),
   https://arxiv.org/abs/2102.02777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2102_02777.InflationDegree

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum

/-!
# Standard Minimal Rational RPF Spelling and Exact Real/Superrational Evaluation

Formalization of rational RPF spelling `γ_{ℚ_r}` (restriction of `γ_{𝕊_r}` to `ℚ`), exact
real evaluation `α_{𝕊_r}` (`rpfRealEval`), and minimal rational sublanguage `𝒟_{r_min}^{(ℚ)}`
with respect to Childress, *Recursive Prime Factorizations: Dyck Words as Numbers*
(`arXiv:2102.02777v4`), under standard Lean axioms.

## Main declarations

* `greatestPrimeBase_eq_nthPrime`, `rpfRatSpellWord`, `stdInfDegree_rpfRatSpellWord_le_one`,
  `rpfRatSpellWord_neg_two_ninths`: greatest prime base bridge, rational spelling `γ_{ℚ_r}`,
  inflationary degree `≤ 1`, and worked `-2/9` example (`RPFs.tex`
  `ex:SpellingOfNegativeTwoNinths`).
* `stdMinRatRPFLang`, `stdMinIntRPFLang`, `toList_mem_stdMinIntRPFLang_iff`,
  `ratCounterexampleWord`, `ratCounterexampleWord_mem_stdQuasiMinRPFLang`: minimal rational and
  integer RPF languages, structural integer theorem, and `((()()))` (`√2`, `ex:SpellingOfSqrtTwo`).
* `rpfRatBasePart`, `rpfRealEval`, `rpfRealEval_ratCounterexampleWord`,
  `irrational_rpfRealEval_ratCounterexampleWord`, `rpfRealEval_rpfRatSpellWord`,
  `stdMinRatRPFLang_ssubset_stdQuasiMinRPFLang`, `toList_mem_stdMinRatRPFLang_iff_chunks`:
  exact real evaluation `α_{𝕊_r}`, `√2` irrationality, left-inverse theorem on `ℚ`, strict
  separation `𝒟_{r_min}^{(ℚ)} < 𝒟_{r_qmin}`, and structural characterization of `stdMinRatRPFLang`.
* `rpfRatSpell`, `rpfRatEvalMin`, `rpfRatEquiv`, `stdMinimalRatInterp`,
  `reducedRatExp`, `exists_unique_stdMinimalRatInterp_repr`: minimal rational bijection,
  `RPF_{ℚ_{r_min}}`, and reduced-fraction representation theorem (retained from `v1`).

## Source correspondence & notes

* `RPFs.tex` Section 3.2–3.3 (`def:MostSignificantPrimeBase`–`ex:SpellingOfSqrtTwo`,
  `def:StdDyckCompleteRationalEvaluation`, `prp:AltStandardQuasiminimalRationalLanguage`).
* In `v4`, the target set of `γ` and `α` was widened from `ℚ` to `𝕊` (incorporating `√2` via
  `((()()))`), while `def:Nonsurjective_Superrational_Spelling` (`RPFs.tex` L1352) still specifies
  an integer exponent sequence (see `Superrationals.lean` for the `v4` `𝕊` disproofs); the
  `ℚ`-only `RPF_{ℚ_{r_min}}` bijection and reduced-fraction theorem below correspond to `v1`
  Theorem 3.1 / Definitions 3.11–3.14.
-/

public section

namespace Papers.arxiv_2102_02777

/-! ### Greatest prime base bridge and standard rational RPF spelling `γ_{ℚ_r}` -/

/-- For nonzero `q` with `|q| ≠ 1`, `greatestPrimeBase q` equals the `(ratMaxPrimeCount q - 1)`-th
prime. -/
theorem greatestPrimeBase_eq_nthPrime {q : ℚ} (hq : q ≠ 0) (hq1 : |q| ≠ 1) :
    greatestPrimeBase q = Nat.nth Nat.Prime (ratMaxPrimeCount q - 1) := by
  simp only [greatestPrimeBase_def, hq, ↓reduceIte, hq1]

/-- For nonzero `q` with `|q| ≠ 1`, `padicValRat (greatestPrimeBase q) q ≠ 0`. -/
theorem padicValRat_greatestPrimeBase_ne_zero {q : ℚ} (hq : q ≠ 0) (hq1 : |q| ≠ 1) :
    padicValRat (greatestPrimeBase q) q ≠ 0 := by
  rw [greatestPrimeBase_eq_nthPrime hq hq1]; exact last_padicValRat_ne_zero hq hq1

private lemma nat_add_two_le_two_pow : ∀ k : ℕ, 2 ≤ k → k + 2 ≤ 2 ^ k
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => by norm_num
  | k + 3, _ => by have := nat_add_two_le_two_pow (k + 2) (by omega); rw [pow_succ']; omega

private def ratSpellMeasure (q : ℚ) : ℕ :=
  if q = 0 then 0 else if q = 1 then 1
  else 2 * (q.num.natAbs + q.den) + (if q < 0 then 1 else 0)

private lemma ratSpellMeasure_abs_lt {q : ℚ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hneg : q < 0) :
    ratSpellMeasure |q| < ratSpellMeasure q := by
  have hnot_neg : ¬ |q| < 0 := not_lt.mpr (abs_nonneg q)
  have hnum_pos : 1 ≤ q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq0)
  have hden_pos : 1 ≤ q.den := q.pos
  have hq_val : ratSpellMeasure q = 2 * (q.num.natAbs + q.den) + 1 := by
    simp [ratSpellMeasure, hq0, hq1, hneg]
  by_cases h1_abs : |q| = 1
  · have h_abs_val : ratSpellMeasure |q| = 1 := by simp [ratSpellMeasure, h1_abs]
    omega
  · have h0_abs : |q| ≠ 0 := abs_ne_zero.mpr hq0
    have hnum_abs : |q|.num.natAbs = q.num.natAbs := by
      rw [abs_of_neg hneg, Rat.neg_num, Int.natAbs_neg]
    have hden_abs : |q|.den = q.den := by rw [abs_of_neg hneg, Rat.neg_den]
    have h_abs_val : ratSpellMeasure |q| = 2 * (q.num.natAbs + q.den) := by
      simp only [ratSpellMeasure, h0_abs, ↓reduceIte, h1_abs, hnot_neg, hnum_abs, hden_abs,
        add_zero]
    omega

private lemma ratSpellMeasure_padicValRat_lt {q : ℚ} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hnot_neg : ¬ q < 0) (i : ℕ) :
    ratSpellMeasure (padicValRat (Nat.nth Nat.Prime i) q : ℚ) < ratSpellMeasure q := by
  have hq_pos : 0 < q := lt_of_le_of_ne (not_lt.mp hnot_neg) hq0.symm
  have hnum_pos : 1 ≤ q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq0)
  have hden_pos : 1 ≤ q.den := q.pos
  have hsum_ge3 : 3 ≤ q.num.natAbs + q.den := by
    by_contra hlt
    have hnum_eq1 : q.num = 1 := by have := Rat.num_pos.mpr hq_pos; omega
    have hden1 : q.den = 1 := by omega
    exact hq1 (by rw [← Rat.num_div_den q, hnum_eq1, hden1]; norm_num)
  have hq_val : ratSpellMeasure q = 2 * (q.num.natAbs + q.den) := by
    simp [ratSpellMeasure, hq0, hq1, hnot_neg]
  set p := Nat.nth Nat.Prime i
  have hp : p.Prime := Nat.prime_nth_prime i
  set a : ℤ := padicValRat p q
  rcases eq_or_ne a 0 with ha0 | ha0
  · rw [hq_val]; simp [ratSpellMeasure, ha0]; omega
  rcases eq_or_ne a 1 with ha1 | ha1
  · rw [hq_val]; simp [ratSpellMeasure, ha1]; omega
  rcases eq_or_ne a (-1) with ham1 | ham1
  · have hval5 : ratSpellMeasure ((-1 : ℤ) : ℚ) = 5 := by norm_num [ratSpellMeasure]
    rw [ham1, hval5, hq_val]; omega
  · set k := a.natAbs
    have ha_val := padicValRat_eq_factorization_sub p hp q
    have hpow_le : 2 ^ k ≤ max q.num.natAbs q.den := by
      rcases (by omega : k ≤ q.num.natAbs.factorization p ∨ k ≤ q.den.factorization p) with
        hkn | hkd
      · refine le_trans ?_ (le_max_left _ _)
        calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
          _ ≤ p ^ q.num.natAbs.factorization p := Nat.pow_le_pow_right hp.pos hkn
          _ ≤ q.num.natAbs := Nat.le_of_dvd hnum_pos (Nat.ordProj_dvd _ _)
      · refine le_trans ?_ (le_max_right _ _)
        calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
          _ ≤ p ^ q.den.factorization p := Nat.pow_le_pow_right hp.pos hkd
          _ ≤ q.den := Nat.le_of_dvd hden_pos (Nat.ordProj_dvd _ _)
    have hk3_le : k + 3 ≤ q.num.natAbs + q.den := by
      have := nat_add_two_le_two_pow k (by omega); omega
    have ha_q0 : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha0
    have ha_q1 : (a : ℚ) ≠ 1 := fun h ↦ ha1 (by exact_mod_cast h)
    have ha_meas_le : ratSpellMeasure (a : ℚ) ≤ 2 * (k + 1) + 1 := by
      simp only [ratSpellMeasure, ha_q0, ↓reduceIte, ha_q1, Rat.num_intCast, Rat.den_intCast]
      split_ifs <;> omega
    rw [hq_val]; omega

/-- The standard RPF rational spelling function `γ_{ℚ_r} : ℚ → DyckWord`. -/
noncomputable def rpfRatSpellWord (q : ℚ) : DyckWord :=
  if _ : q = 0 then 0
  else if _ : q = 1 then emptyPair
  else if _ : q < 0 then rpfRatSpellWord |q| + emptyPair
  else
    ((List.range (ratMaxPrimeCount q)).attach.map fun ⟨i, _⟩ ↦
      (rpfRatSpellWord (padicValRat (Nat.nth Nat.Prime i) q : ℚ)).nest).sum
termination_by ratSpellMeasure q
decreasing_by
  · exact ratSpellMeasure_abs_lt ‹_› ‹_› ‹_›
  · exact ratSpellMeasure_padicValRat_lt ‹_› ‹_› ‹_› i

@[simp] theorem rpfRatSpellWord_zero : rpfRatSpellWord 0 = 0 := by rw [rpfRatSpellWord]; simp
@[simp] theorem rpfRatSpellWord_one : rpfRatSpellWord 1 = emptyPair := by rw [rpfRatSpellWord]; simp

/-- Recursive equation `γ_{ℚ_r}(q) = γ_{ℚ_r}(|q|) ⌢ ()` for `q < 0`. -/
theorem rpfRatSpellWord_of_neg {q : ℚ} (hq : q < 0) :
    rpfRatSpellWord q = rpfRatSpellWord |q| + emptyPair := by
  conv_lhs => rw [rpfRatSpellWord]; simp [hq.ne, (lt_trans hq zero_lt_one).ne, hq]

@[simp] theorem rpfRatSpellWord_neg_one : rpfRatSpellWord (-1) = contiguousEmptyPairs 2 := by
  rw [rpfRatSpellWord_of_neg (by norm_num), abs_neg, abs_one, rpfRatSpellWord_one,
    contiguousEmptyPairs_succ, contiguousEmptyPairs_one]

/-- Recursive equation for `rpfRatSpellWord q` when `0 < q` and `q ≠ 1`. -/
theorem rpfRatSpellWord_of_pos_ne_one {q : ℚ} (hpos : 0 < q) (hne1 : q ≠ 1) :
    rpfRatSpellWord q =
      ((List.range (ratMaxPrimeCount q)).map fun i ↦
        (rpfRatSpellWord (padicValRat (Nat.nth Nat.Prime i) q : ℚ)).nest).sum := by
  conv_lhs => rw [rpfRatSpellWord]
  simp only [hpos.ne', ↓reduceDIte, hne1, not_lt.mpr hpos.le]
  congr 1; exact List.ext_getElem (by simp) fun i _ _ ↦ by simp

/-- Indexed `bigOPlus` formula for `(rpfRatSpellWord q).toList` when `0 < q` and `q ≠ 1`. -/
theorem rpfRatSpellWord_toList_of_pos_ne_one {q : ℚ} (hpos : 0 < q) (hne1 : q ≠ 1) :
    (rpfRatSpellWord q).toList =
      bigOPlus 1 (ratMaxPrimeCount q) fun k ↦
        [DyckStep.U] ++
          (rpfRatSpellWord (padicValRat (Nat.nth Nat.Prime (k - 1)) q : ℚ)).toList ++
          [DyckStep.D] := by
  rw [rpfRatSpellWord_of_pos_ne_one hpos hne1, dyckWord_toList_sum, List.map_map, bigOPlus_def]
  have hm : 1 ≤ ratMaxPrimeCount q :=
    ratMaxPrimeCount_pos_of_abs_ne_one hpos.ne' (by rwa [abs_of_pos hpos])
  simp only [hm, ↓reduceIte, Nat.add_sub_cancel_left]; rfl

@[simp] theorem rpfRatSpellWord_eq_zero_iff (q : ℚ) : rpfRatSpellWord q = 0 ↔ q = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rpfRatSpellWord_zero⟩
  rcases lt_trichotomy q 0 with hneg | rfl | hpos
  · rw [rpfRatSpellWord_of_neg hneg, add_eq_zero] at h; exact absurd h.2 emptyPair_ne_zero
  · rfl
  · by_cases h1 : q = 1
    · subst h1; simp at h
    · rw [rpfRatSpellWord_of_pos_ne_one hpos h1] at h
      have hm := ratMaxPrimeCount_pos_of_abs_ne_one hpos.ne' (by rwa [abs_of_pos hpos])
      obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      rw [hm', List.range_succ_eq_map, List.map_cons, List.sum_cons, add_eq_zero] at h
      exact absurd h.1 DyckWord.nest_ne_zero

/-- On natural numbers `n : ℕ`, `rpfRatSpellWord (n : ℚ)` agrees with `rpfNatSpellWord n`. -/
@[simp] theorem rpfRatSpellWord_natCast (n : ℕ) :
    rpfRatSpellWord (n : ℚ) = rpfNatSpellWord n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_trichotomy n 1 with hn0 | rfl | hn1
    · obtain rfl : n = 0 := by omega
      simp
    · simp [emptyPair_def]
    · have hpos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
      have hne1 : (n : ℚ) ≠ 1 := by exact_mod_cast (by omega : n ≠ 1)
      rw [rpfRatSpellWord_of_pos_ne_one hpos hne1, rpfNatSpellWord_of_one_lt hn1,
        ratMaxPrimeCount_natCast]
      congr 1; refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
      simp only [List.getElem_map, List.getElem_range]; congr 1
      have hval : padicValRat (Nat.nth Nat.Prime i) (n : ℚ) =
          (n.factorization (Nat.nth Nat.Prime i) : ℤ) := by
        rw [padicValRat_eq_factorization_sub _ (Nat.prime_nth_prime i),
          show (n : ℚ).num.natAbs = n by simp, Rat.den_natCast, Nat.factorization_one]; simp
      rw [hval, Int.cast_natCast]; exact ih _ (factorization_lt_self hn1)

/-- For positive `n : ℕ`, `rpfRatSpellWord (-(n : ℚ)) = rpfNatSpellWord n + emptyPair`. -/
theorem rpfRatSpellWord_neg_natCast {n : ℕ} (hn : 0 < n) :
    rpfRatSpellWord (-(n : ℚ)) = rpfNatSpellWord n + emptyPair := by
  rw [rpfRatSpellWord_of_neg (neg_lt_zero.mpr (Nat.cast_pos.mpr hn)), abs_neg,
    abs_of_nonneg (Nat.cast_nonneg n), rpfRatSpellWord_natCast]

private lemma rpfRatSpellWord_last_chunk_ne_empty {q : ℚ} (hpos : 0 < q) (hne1 : q ≠ 1) :
    ∃ hne : dyckChunks (rpfRatSpellWord q) ≠ [],
      (dyckChunks (rpfRatSpellWord q)).getLast hne ≠ emptyPair := by
  rw [rpfRatSpellWord_of_pos_ne_one hpos hne1, dyckChunks_sum_nest]
  have hq1 : |q| ≠ 1 := by rwa [abs_of_pos hpos]
  have hm := ratMaxPrimeCount_pos_of_abs_ne_one hpos.ne' hq1
  refine ⟨by simp [hm.ne'], ?_⟩
  rw [List.getLast_eq_getElem]
  simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
  intro heq
  have hin : rpfRatSpellWord (padicValRat (Nat.nth Nat.Prime (ratMaxPrimeCount q - 1)) q : ℚ) =
      0 := by simpa [emptyPair_def] using congrArg DyckWord.insidePart heq
  rw [rpfRatSpellWord_eq_zero_iff, Int.cast_eq_zero] at hin
  exact last_padicValRat_ne_zero hpos.ne' hq1 hin

private lemma stdInfDegree_rpfRatSpellWord_le_one_aux :
    ∀ k : ℕ, ∀ q : ℚ, ratSpellMeasure q = k → stdInfDegree (rpfRatSpellWord q) ≤ 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro q hk
    rcases lt_trichotomy q 0 with hneg | rfl | hpos
    · have hih := ih _ (hk ▸ ratSpellMeasure_abs_lt hneg.ne (by linarith) hneg) |q| rfl
      rw [rpfRatSpellWord_of_neg hneg]
      by_cases h1 : |q| = 1
      · have h2 : emptyPair + emptyPair = contiguousEmptyPairs 2 := by
          rw [contiguousEmptyPairs_succ, contiguousEmptyPairs_one]
        rw [h1, rpfRatSpellWord_one, h2, stdInfDegree_contiguousEmptyPairs]
      · obtain ⟨hne, hlast⟩ := rpfRatSpellWord_last_chunk_ne_empty (abs_pos.mpr hneg.ne) h1
        have hne_u : rpfRatSpellWord |q| ≠ 0 := by
          rw [ne_eq, rpfRatSpellWord_eq_zero_iff, abs_eq_zero]; exact hneg.ne
        have htec : trailingEmptyCount (rpfRatSpellWord |q| + emptyPair) = 1 := by
          simpa [contiguousEmptyPairs_one] using
            trailingEmptyCount_add_contiguousEmptyPairs hne_u hlast 1
        rw [stdInfDegree_le_iff, htec]
        refine ⟨le_rfl, fun c hc ↦ ?_⟩
        rw [dyckChunks_add, dyckChunks_emptyPair, List.mem_append, List.mem_singleton] at hc
        exact hc.elim (fun hcu ↦ ((stdInfDegree_le_iff _ 1).mp hih).2 c hcu)
          (fun hce ↦ by simp [hce])
    · simp
    · by_cases h1 : q = 1
      · subst h1
        rw [rpfRatSpellWord_one, ← contiguousEmptyPairs_one, stdInfDegree_contiguousEmptyPairs]
        simp
      · obtain ⟨hne, hlast⟩ := rpfRatSpellWord_last_chunk_ne_empty hpos h1
        have hne_q : rpfRatSpellWord q ≠ 0 := (rpfRatSpellWord_eq_zero_iff q).not.mpr hpos.ne'
        have htec : trailingEmptyCount (rpfRatSpellWord q) = 0 := by
          simpa using trailingEmptyCount_add_contiguousEmptyPairs hne_q hlast 0
        rw [stdInfDegree_le_iff, htec]
        refine ⟨Nat.zero_le 1, fun c hc ↦ ?_⟩
        rw [rpfRatSpellWord_of_pos_ne_one hpos h1, dyckChunks_sum_nest, List.mem_map] at hc
        rcases hc with ⟨i, _, rfl⟩; rw [DyckWord.insidePart_nest]
        exact ih _ (hk ▸ ratSpellMeasure_padicValRat_lt hpos.ne' h1 (not_lt.mpr hpos.le) i) _ rfl

/-- Every rational spelling `rpfRatSpellWord q` has standard inflationary degree at most `1`. -/
theorem stdInfDegree_rpfRatSpellWord_le_one (q : ℚ) : stdInfDegree (rpfRatSpellWord q) ≤ 1 :=
  stdInfDegree_rpfRatSpellWord_le_one_aux (ratSpellMeasure q) q rfl

/-- Every rational spelling `(rpfRatSpellWord q).toList` lies in `stdQuasiMinRPFLang`. -/
theorem rpfRatSpellWord_mem_stdQuasiMinRPFLang (q : ℚ) :
    (rpfRatSpellWord q).toList ∈ stdQuasiMinRPFLang :=
  (toList_mem_stdQuasiMinRPFLang_iff (rpfRatSpellWord q)).mpr
    (stdInfDegree_rpfRatSpellWord_le_one q)

private lemma padicValRat_nthPrime_zpow {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (b : ℤ) :
    padicValRat r ((p : ℚ) ^ b) = if p = r then b else 0 := by
  let _ : Fact r.Prime := ⟨hr⟩
  rw [padicValRat.zpow (p : ℚ)]
  by_cases hpr : p = r
  · subst hpr; simp
  · simp only [hpr, ↓reduceIte]
    rw [padicValRat_eq_factorization_sub r hr (p : ℚ), show (p : ℚ).num.natAbs = p by simp,
      Rat.den_natCast p, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]
    have hfz : p.factorization r = 0 := (Nat.factorization_eq_zero_iff p r).mpr
      (.inr (.inl fun hd ↦ hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd).symm))
    simp [hfz]

private lemma padicValRat_fin_prod {r : ℕ} (hr : r.Prime) :
    ∀ {n : ℕ} (f : Fin n → ℚ), (∀ i, f i ≠ 0) →
      padicValRat r (∏ i : Fin n, f i) = ∑ i : Fin n, padicValRat r (f i)
  | 0, _, _ => by let _ : Fact r.Prime := ⟨hr⟩; simp
  | n + 1, f, hf => by
    let _ : Fact r.Prime := ⟨hr⟩
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ,
      padicValRat.mul (hf 0) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hf _),
      padicValRat_fin_prod hr (fun i ↦ f i.succ) (fun i ↦ hf _)]

private lemma padicValRat_prod_nthPrime (exps : List ℤ) (j : ℕ) :
    padicValRat (Nat.nth Nat.Prime j)
        (∏ i : Fin exps.length, (Nat.nth Nat.Prime i.1 : ℚ) ^ exps[i]) =
      if h : j < exps.length then exps[j] else 0 := by
  have hj_prime := Nat.prime_nth_prime j
  rw [padicValRat_fin_prod hj_prime _ fun i ↦
    zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_nth_prime i.1).ne_zero)]
  have hterm : ∀ i : Fin exps.length,
      padicValRat (Nat.nth Nat.Prime j) ((Nat.nth Nat.Prime i.1 : ℚ) ^ exps[i]) =
        if i.1 = j then exps[i] else 0 := fun i ↦ by
    rw [padicValRat_nthPrime_zpow hj_prime (Nat.prime_nth_prime i.1) exps[i]]
    by_cases hij : i.1 = j
    · subst hij; simp
    · have hne : Nat.nth Nat.Prime i.1 ≠ Nat.nth Nat.Prime j :=
        fun heq ↦ hij ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective heq)
      simp [hij, hne]
  simp_rw [hterm]
  by_cases hj : j < exps.length
  · simp only [hj, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro i _ hi; simp [show i.1 ≠ j from fun h ↦ hi (Fin.ext h)]
    · simp
  · simp only [hj, ↓reduceDIte]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [show i.1 ≠ j from fun h ↦ hj (h ▸ i.2)]

private lemma ratMaxPrimeCount_prod_nthPrime {exps : List ℤ} (hne : exps ≠ [])
    (hlast : exps.getLast hne ≠ 0) :
    ratMaxPrimeCount (∏ i : Fin exps.length, (Nat.nth Nat.Prime i.1 : ℚ) ^ exps[i]) =
      exps.length := by
  set q := ∏ i : Fin exps.length, (Nat.nth Nat.Prime i.1 : ℚ) ^ exps[i]
  have hpos : 0 < q :=
    Finset.prod_pos fun i _ ↦ zpow_pos (Nat.cast_pos.mpr (Nat.prime_nth_prime i.1).pos) _
  have hlen_pos : 0 < exps.length := List.length_pos_iff.mpr hne
  have hlast_pv : padicValRat (Nat.nth Nat.Prime (exps.length - 1)) q ≠ 0 := by
    rw [padicValRat_prod_nthPrime]
    simp only [Nat.sub_lt hlen_pos one_pos, ↓reduceDIte]
    simpa [List.getLast_eq_getElem] using hlast
  have hne1 : |q| ≠ 1 := fun h1 ↦ by
    have hq1 : q = 1 := by rwa [abs_of_pos hpos] at h1
    let _ : Fact (Nat.nth Nat.Prime (exps.length - 1)).Prime := ⟨Nat.prime_nth_prime _⟩
    rw [hq1, padicValRat.one] at hlast_pv; exact hlast_pv rfl
  refine le_antisymm ?_ ?_
  · by_contra hgt
    have hr_pos := ratMaxPrimeCount_pos_of_abs_ne_one hpos.ne' hne1
    have hnz := last_padicValRat_ne_zero hpos.ne' hne1
    rw [padicValRat_prod_nthPrime] at hnz
    simp only [show ¬ ratMaxPrimeCount q - 1 < exps.length by omega, ↓reduceDIte] at hnz
    exact hnz rfl
  · by_contra hlt; exact hlast_pv (padicValRat_nthPrime_eq_zero_of_le (by omega))

/-- Spelling of a rational prime-power product `∏ p_i^{exps[i]}` with nonzero final exponent as the
sum of nested spellings of `exps`. -/
theorem rpfRatSpellWord_prod_nthPrime {exps : List ℤ} (hne : exps ≠ [])
    (hlast : exps.getLast hne ≠ 0) :
    rpfRatSpellWord (∏ i : Fin exps.length, (Nat.nth Nat.Prime i.1 : ℚ) ^ exps[i]) =
      (exps.map fun e : ℤ ↦ (rpfRatSpellWord (e : ℚ)).nest).sum := by
  set q := ∏ i : Fin exps.length, (Nat.nth Nat.Prime i.1 : ℚ) ^ exps[i]
  have hpos : 0 < q :=
    Finset.prod_pos fun i _ ↦ zpow_pos (Nat.cast_pos.mpr (Nat.prime_nth_prime i.1).pos) _
  have hlen_pos : 0 < exps.length := List.length_pos_iff.mpr hne
  have hne1 : q ≠ 1 := fun h1 ↦ by
    have hlast_pv := padicValRat_prod_nthPrime exps (exps.length - 1)
    change padicValRat (Nat.nth Nat.Prime (exps.length - 1)) q = _ at hlast_pv
    let _ : Fact (Nat.nth Nat.Prime (exps.length - 1)).Prime := ⟨Nat.prime_nth_prime _⟩
    rw [h1, padicValRat.one] at hlast_pv
    simp only [Nat.sub_lt hlen_pos one_pos, ↓reduceDIte] at hlast_pv
    exact hlast (by simpa [List.getLast_eq_getElem] using hlast_pv.symm)
  rw [rpfRatSpellWord_of_pos_ne_one hpos hne1, ratMaxPrimeCount_prod_nthPrime hne hlast]
  congr 1; refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  have hi : i < exps.length := by simpa using hi2
  rw [List.getElem_map, List.getElem_map, List.getElem_range, padicValRat_prod_nthPrime]
  simp only [hi, ↓reduceDIte]

private lemma nth_prime_one_eq_three : Nat.nth Nat.Prime 1 = 3 := by
  rw [← (by decide : Nat.count Nat.Prime 3 = 1)]; exact Nat.nth_count (by decide)

private lemma prod_fin_eq_len_eq_rat {n m : ℕ} (h : n = m) (f : Fin n → ℚ) (g : Fin m → ℚ)
    (hf : ∀ i (hi : i < n), f ⟨i, hi⟩ = g ⟨i, h ▸ hi⟩) :
    (∏ i : Fin n, f i) = ∏ i : Fin m, g i := by
  subst h; congr 1; funext i; exact hf i.1 i.2

/-- Worked example (`RPFs.tex` Section 3.2, `L1378`):
`rpfRatSpellWord (-2 / 9) = (())((())())()`. -/
theorem rpfRatSpellWord_neg_two_ninths :
    rpfRatSpellWord (-2 / 9) = emptyPair.nest + (emptyPair.nest + emptyPair).nest + emptyPair := by
  have hpos_spell := rpfRatSpellWord_prod_nthPrime (exps := [1, -2]) (by simp) (by simp)
  have h29 : (∏ i : Fin ([1, -2] : List ℤ).length,
      (Nat.nth Nat.Prime i.1 : ℚ) ^ ([1, -2] : List ℤ)[i]) = 2 / 9 := by
    rw [prod_fin_eq_len_eq_rat (by simp : ([1, -2] : List ℤ).length = 2) _
      (fun i : Fin 2 ↦ (Nat.nth Nat.Prime i.1 : ℚ) ^ ([1, -2] : List ℤ)[i.1]) (fun _ _ ↦ rfl),
      Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ,
      Nat.nth_prime_zero_eq_two, nth_prime_one_eq_three]
    norm_num
  rw [h29] at hpos_spell
  have hm2 : rpfRatSpellWord (-2 : ℚ) = emptyPair.nest + emptyPair := by
    have h2 : rpfNatSpellWord 2 = emptyPair.nest := by
      simpa [emptyPair_def] using rpfNatSpellWord_two
    simpa [h2] using rpfRatSpellWord_neg_natCast (n := 2) (by omega)
  rw [rpfRatSpellWord_of_neg (by norm_num), show |(-2 / 9 : ℚ)| = 2 / 9 by norm_num, hpos_spell]
  simp [hm2, add_assoc]

/-! ### Minimal rational/integer RPF languages and counterexample `((()()))` -/

/-- The standard minimal RPF rational language `range γ_{ℚ_r}`. -/
noncomputable def stdMinRatRPFLang : Language DyckStep :=
  Set.range fun q : ℚ ↦ (rpfRatSpellWord q).toList

theorem stdMinRatRPFLang_def :
    stdMinRatRPFLang = Set.range fun q : ℚ ↦ (rpfRatSpellWord q).toList := by rfl

@[simp] theorem mem_stdMinRatRPFLang_iff (w : List DyckStep) :
    w ∈ stdMinRatRPFLang ↔ ∃ q : ℚ, (rpfRatSpellWord q).toList = w := by rfl

theorem rpfRatSpellWord_mem_stdMinRatRPFLang (q : ℚ) :
    (rpfRatSpellWord q).toList ∈ stdMinRatRPFLang := ⟨q, rfl⟩

/-- `stdMinRatRPFLang ≤ stdQuasiMinRPFLang`. -/
theorem stdMinRatRPFLang_le_stdQuasiMinRPFLang :
    stdMinRatRPFLang ≤ stdQuasiMinRPFLang := by
  rintro _ ⟨q, rfl⟩; exact rpfRatSpellWord_mem_stdQuasiMinRPFLang q

/-- The standard minimal RPF integer language `range (γ_{ℚ_r} ∘ (↑ : ℤ → ℚ))`. -/
noncomputable def stdMinIntRPFLang : Language DyckStep :=
  Set.range fun z : ℤ ↦ (rpfRatSpellWord (z : ℚ)).toList

theorem stdMinIntRPFLang_def :
    stdMinIntRPFLang = Set.range fun z : ℤ ↦ (rpfRatSpellWord (z : ℚ)).toList := by rfl

@[simp] theorem mem_stdMinIntRPFLang_iff (w : List DyckStep) :
    w ∈ stdMinIntRPFLang ↔ ∃ z : ℤ, (rpfRatSpellWord (z : ℚ)).toList = w := by rfl

/-- Non-numerical structural characterization of `stdMinIntRPFLang`. -/
theorem toList_mem_stdMinIntRPFLang_iff (d : DyckWord) :
    d.toList ∈ stdMinIntRPFLang ↔
      d.toList ∈ stdMinNatRPFLang ∨
        ∃ u : DyckWord, u ≠ 0 ∧ u.toList ∈ stdMinNatRPFLang ∧ d = u + emptyPair := by
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz⟩
    have hd : d = rpfRatSpellWord (z : ℚ) := DyckWord.ext hz.symm
    rcases le_or_gt 0 z with hz0 | hz0
    · left
      have hzq : (z : ℚ) = (z.natAbs : ℚ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hz0]
      rw [hd, hzq, rpfRatSpellWord_natCast]; exact rpfNatSpellWord_mem_stdMinNatRPFLang _
    · right
      have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz0.ne
      have hz_eq : z = -(z.natAbs : ℤ) := by omega
      have hzq : (z : ℚ) = -(z.natAbs : ℚ) := by
        rw [← Int.cast_natCast, ← Int.cast_neg]; exact congrArg Int.cast hz_eq
      refine ⟨rpfNatSpellWord z.natAbs, (rpfNatSpellWord_eq_zero_iff _).not.mpr hpos.ne',
        rpfNatSpellWord_mem_stdMinNatRPFLang _, ?_⟩
      rw [hd, hzq, rpfRatSpellWord_neg_natCast hpos]
  · rintro (hd_nat | ⟨u, hu_ne, hu_nat, rfl⟩)
    · obtain ⟨n, hn⟩ := (mem_stdMinNatRPFLang_iff d.toList).mp hd_nat
      exact ⟨(n : ℤ), by simpa using hn⟩
    · obtain ⟨n, hn⟩ := (mem_stdMinNatRPFLang_iff u.toList).mp hu_nat
      have hu_eq : u = rpfNatSpellWord n := DyckWord.ext hn.symm
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ hu_ne (by simp [hu_eq, h0])
      exact ⟨-(n : ℤ), by simp [rpfRatSpellWord_neg_natCast hn_pos, hu_eq]⟩

/-- The Dyck word `((()()))`, a member of `stdQuasiMinRPFLang` evaluating to `√2`. -/
def ratCounterexampleWord : DyckWord := (contiguousEmptyPairs 2).nest.nest

theorem ratCounterexampleWord_def :
    ratCounterexampleWord = (contiguousEmptyPairs 2).nest.nest := by rfl

/-- `ratCounterexampleWord = ((()()))` belongs to `stdQuasiMinRPFLang`. -/
theorem ratCounterexampleWord_mem_stdQuasiMinRPFLang :
    ratCounterexampleWord.toList ∈ stdQuasiMinRPFLang := by
  have hnest_tec : ∀ d : DyckWord, d ≠ 0 → trailingEmptyCount d.nest = 0 := fun d hd ↦ by
    have hlast : (dyckChunks d.nest).getLast (by simp) ≠ emptyPair := by
      simp only [dyckChunks_nest, List.getLast_singleton]
      intro h; exact hd (by simpa [emptyPair_def] using congrArg DyckWord.insidePart h)
    simpa using trailingEmptyCount_add_contiguousEmptyPairs DyckWord.nest_ne_zero hlast 0
  rw [ratCounterexampleWord_def, toList_mem_stdQuasiMinRPFLang_iff_chunks]
  refine ⟨by rw [hnest_tec _ DyckWord.nest_ne_zero]; norm_num, fun c hc ↦ ?_⟩
  rw [dyckChunks_nest, List.mem_singleton] at hc; subst hc
  rw [DyckWord.insidePart_nest, toList_mem_stdQuasiMinRPFLang_iff_chunks]
  refine ⟨by rw [hnest_tec _ (by simp)]; norm_num, fun c' hc' ↦ ?_⟩
  rw [dyckChunks_nest, List.mem_singleton] at hc'; subst hc'
  rw [DyckWord.insidePart_nest, toList_mem_stdQuasiMinRPFLang_iff,
    stdInfDegree_contiguousEmptyPairs]

/-! ### Exact real evaluation `α_{ℚ_r}` and irrational `√2` counterexample -/

/-- Base word `w'` obtained from `w` by stripping its longest trailing block of empty pairs while
retaining at least one chunk when `w ≠ 0`. -/
def rpfRatBasePart (w : DyckWord) : DyckWord :=
  ((dyckChunks w).take ((dyckChunks w).length - trailingEmptyCount w)).sum

theorem rpfRatBasePart_def (w : DyckWord) :
    rpfRatBasePart w =
      ((dyckChunks w).take ((dyckChunks w).length - trailingEmptyCount w)).sum := by rfl

@[simp] theorem rpfRatBasePart_zero : rpfRatBasePart 0 = 0 := by simp [rpfRatBasePart_def]

@[simp] theorem rpfRatBasePart_emptyPair : rpfRatBasePart emptyPair = emptyPair := by
  rw [rpfRatBasePart_def, ← contiguousEmptyPairs_one, dyckChunks_contiguousEmptyPairs,
    trailingEmptyCount_contiguousEmptyPairs]
  simp [contiguousEmptyPairs_one]

@[simp] theorem rpfRatBasePart_contiguousEmptyPairs_succ (k : ℕ) :
    rpfRatBasePart (contiguousEmptyPairs (k + 1)) = emptyPair := by
  rw [rpfRatBasePart_def, dyckChunks_contiguousEmptyPairs, trailingEmptyCount_contiguousEmptyPairs]
  simp

/-- For nonzero `u` whose last chunk is not `()`, `rpfRatBasePart (u + ()^k) = u`. -/
theorem rpfRatBasePart_add_contiguousEmptyPairs {u : DyckWord} (hu : u ≠ 0)
    (hlast : (dyckChunks u).getLast (by simpa using hu) ≠ emptyPair) (k : ℕ) :
    rpfRatBasePart (u + contiguousEmptyPairs k) = u := by
  rw [rpfRatBasePart_def, trailingEmptyCount_add_contiguousEmptyPairs hu hlast k,
    dyckChunks_add, dyckChunks_contiguousEmptyPairs, List.length_append, List.length_replicate,
    Nat.add_sub_cancel, List.take_left, dyckChunks_sum]

theorem dyckChunks_rpfRatBasePart (w : DyckWord) :
    dyckChunks (rpfRatBasePart w) =
      (dyckChunks w).take ((dyckChunks w).length - trailingEmptyCount w) := by
  rw [rpfRatBasePart_def]
  exact dyckChunks_sum_of_forall_isNested fun c hc ↦
    mem_dyckChunks_isNested (List.mem_of_mem_take hc)

private lemma mem_dyckChunks_rpfRatBasePart_mem {w c : DyckWord}
    (hc : c ∈ dyckChunks (rpfRatBasePart w)) : c ∈ dyckChunks w := by
  rw [dyckChunks_rpfRatBasePart] at hc; exact List.mem_of_mem_take hc

/-- Canonical split `rpfRatBasePart w ≠ 0 ∧ rpfRatBasePart w + ()^{trailingEmptyCount w} = w`. -/
theorem rpfRatBasePart_add_trailing {w : DyckWord} (hw : w ≠ 0) :
    rpfRatBasePart w ≠ 0 ∧ rpfRatBasePart w + contiguousEmptyPairs (trailingEmptyCount w) = w := by
  rcases trailingEmptyCount_split w with ⟨k, rfl, htec⟩ | ⟨u, hu, hlast, hw_eq⟩
  · rcases k with _ | k
    · simp at hw
    · rw [rpfRatBasePart_contiguousEmptyPairs_succ, htec, Nat.add_sub_cancel]
      exact ⟨emptyPair_ne_zero, (contiguousEmptyPairs_succ_left k).symm⟩
  · have hbase : rpfRatBasePart w = u := by
      conv_lhs => rw [hw_eq]
      exact rpfRatBasePart_add_contiguousEmptyPairs hu hlast _
    exact ⟨hbase ▸ hu, hbase ▸ hw_eq.symm⟩

/-- Maximality of `trailingEmptyCount w` in Definition 3.12 (`v1` Definition 3.11). -/
theorem trailingEmptyCount_max_of_add_contiguousEmptyPairs {w w' : DyckWord} {k : ℕ}
    (hw' : w' ≠ 0) (h : w = w' + contiguousEmptyPairs k) : k ≤ trailingEmptyCount w := by
  rcases trailingEmptyCount_split w' with ⟨m, rfl, _⟩ | ⟨u, hu, hlast, hw'eq⟩
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ hw' (h0 ▸ contiguousEmptyPairs_zero)
    rw [h, ← contiguousEmptyPairs_add, trailingEmptyCount_contiguousEmptyPairs]; omega
  · rw [h, hw'eq, add_assoc, ← contiguousEmptyPairs_add,
      trailingEmptyCount_add_contiguousEmptyPairs hu hlast]; omega

private lemma rpfRatBasePart_add_contiguousEmptyPairs_of_ne_zero {w : DyckWord} (hw : w ≠ 0)
    (k : ℕ) : rpfRatBasePart (w + contiguousEmptyPairs k) = rpfRatBasePart w := by
  rcases trailingEmptyCount_split w with ⟨m, rfl, _⟩ | ⟨u, hu, hlast, hw_eq⟩
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ hw (h0 ▸ contiguousEmptyPairs_zero)
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [← contiguousEmptyPairs_add, show m' + 1 + k = (m' + k) + 1 by omega,
      rpfRatBasePart_contiguousEmptyPairs_succ, rpfRatBasePart_contiguousEmptyPairs_succ]
  · conv_lhs => rw [hw_eq, add_assoc, ← contiguousEmptyPairs_add,
      rpfRatBasePart_add_contiguousEmptyPairs hu hlast]
    conv_rhs => rw [hw_eq, rpfRatBasePart_add_contiguousEmptyPairs hu hlast]

private lemma trailingEmptyCount_add_contiguousEmptyPairs_of_ne_zero {w : DyckWord} (hw : w ≠ 0)
    (k : ℕ) : trailingEmptyCount (w + contiguousEmptyPairs k) = trailingEmptyCount w + k := by
  rcases trailingEmptyCount_split w with ⟨m, rfl, _⟩ | ⟨u, hu, hlast, hw_eq⟩
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ hw (h0 ▸ contiguousEmptyPairs_zero)
    rw [← contiguousEmptyPairs_add, trailingEmptyCount_contiguousEmptyPairs,
      trailingEmptyCount_contiguousEmptyPairs]; omega
  · conv_lhs => rw [hw_eq, add_assoc, ← contiguousEmptyPairs_add,
      trailingEmptyCount_add_contiguousEmptyPairs hu hlast]

/-- The standard RPF evaluation function `α_{𝕊_r} : DyckWord → ℝ` (exact real-valued
formula matching Definition 3.12 (`v1` Definition 3.11, `α_{ℚ_r}`) on all Dyck words). -/
noncomputable def rpfRealEval (w : DyckWord) : ℝ :=
  if _ : w = 0 then 0
  else
    (-1 : ℝ) ^ trailingEmptyCount w *
      ∏ i : Fin (dyckChunks (rpfRatBasePart w)).length,
        (Nat.nth Nat.Prime i.1 : ℝ) ^ rpfRealEval ((dyckChunks (rpfRatBasePart w))[i].insidePart)
termination_by w.semilength
decreasing_by
  have hmem : (dyckChunks (rpfRatBasePart w))[i] ∈ dyckChunks w :=
    mem_dyckChunks_rpfRatBasePart_mem (List.getElem_mem _)
  exact lt_of_lt_of_le (DyckWord.semilength_insidePart_lt (mem_dyckChunks_ne_zero hmem))
    (by simpa [dyckChunks_sum w] using semilength_mem_sum_le_of_mem hmem)

@[simp] theorem rpfRealEval_zero : rpfRealEval 0 = 0 := by rw [rpfRealEval]; simp

/-- Recursive product formula for `rpfRealEval w` on nonzero `DyckWord`s. -/
theorem rpfRealEval_of_ne_zero {w : DyckWord} (hw : w ≠ 0) :
    rpfRealEval w =
      (-1 : ℝ) ^ trailingEmptyCount w *
        ∏ i : Fin (dyckChunks (rpfRatBasePart w)).length,
          (Nat.nth Nat.Prime i.1 : ℝ) ^
            rpfRealEval ((dyckChunks (rpfRatBasePart w))[i].insidePart) := by
  conv_lhs => rw [rpfRealEval]
  simp only [hw, ↓reduceDIte]

private lemma prod_fin_eq_len_eq_real {n m : ℕ} (h : n = m) (f : Fin n → ℝ) (g : Fin m → ℝ)
    (hf : ∀ i (hi : i < n), f ⟨i, hi⟩ = g ⟨i, h ▸ hi⟩) :
    (∏ i : Fin n, f i) = ∏ i : Fin m, g i := by
  subst h; congr 1; funext i; exact hf i.1 i.2

private lemma rpfRealEval_prod_eq_of_base {w u : DyckWord} (hw : w ≠ 0)
    (hbase : rpfRatBasePart w = u) :
    rpfRealEval w =
      (-1 : ℝ) ^ trailingEmptyCount w *
        ∏ i : Fin (dyckChunks u).length,
          (Nat.nth Nat.Prime i.1 : ℝ) ^ rpfRealEval ((dyckChunks u)[i].insidePart) := by
  subst hbase; exact rpfRealEval_of_ne_zero hw

private lemma prod_fin_one_real {l : List DyckWord} (hl : l.length = 1) (f : DyckWord → ℝ) :
    (∏ i : Fin l.length, (Nat.nth Nat.Prime i.1 : ℝ) ^ f l[i].insidePart) =
      (2 : ℝ) ^ f (l[0]'(by omega)).insidePart := by
  have h := prod_fin_eq_len_eq_real hl
    (fun i : Fin l.length ↦ (Nat.nth Nat.Prime i.1 : ℝ) ^ f l[i].insidePart)
    (fun _ : Fin 1 ↦ (2 : ℝ) ^ f (l[0]'(by omega)).insidePart)
    fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      simp only [Nat.nth_prime_zero_eq_two, Nat.cast_ofNat]
      rfl
  rw [h, Fin.prod_univ_one]

@[simp] theorem rpfRealEval_emptyPair : rpfRealEval emptyPair = 1 := by
  rw [rpfRealEval_prod_eq_of_base emptyPair_ne_zero rpfRatBasePart_emptyPair,
    prod_fin_one_real (by simp)]
  have htec : trailingEmptyCount emptyPair = 0 := by
    simpa [contiguousEmptyPairs_one] using trailingEmptyCount_contiguousEmptyPairs 1
  simp [htec]

/-- Appending `k` contiguous empty pairs to any nonzero `w` multiplies `rpfRealEval w` by
`(-1)^k`. -/
theorem rpfRealEval_add_contiguousEmptyPairs {w : DyckWord} (hw : w ≠ 0) (k : ℕ) :
    rpfRealEval (w + contiguousEmptyPairs k) = (-1 : ℝ) ^ k * rpfRealEval w := by
  have hwk : w + contiguousEmptyPairs k ≠ 0 := by simp [hw]
  rw [rpfRealEval_prod_eq_of_base hwk (rpfRatBasePart_add_contiguousEmptyPairs_of_ne_zero hw k),
    trailingEmptyCount_add_contiguousEmptyPairs_of_ne_zero hw k, rpfRealEval_of_ne_zero hw,
    pow_add]
  ring

/-- Appending a single trailing `emptyPair` to any nonzero `w` negates `rpfRealEval w`. -/
theorem rpfRealEval_add_emptyPair {w : DyckWord} (hw : w ≠ 0) :
    rpfRealEval (w + emptyPair) = - rpfRealEval w := by
  simpa [contiguousEmptyPairs_one] using rpfRealEval_add_contiguousEmptyPairs hw 1

@[simp] theorem rpfRealEval_contiguousEmptyPairs (k : ℕ) :
    rpfRealEval (contiguousEmptyPairs k) = if k = 0 then 0 else (-1 : ℝ) ^ (k - 1) := by
  rcases k with _ | k
  · simp
  · have h := rpfRealEval_add_contiguousEmptyPairs emptyPair_ne_zero k
    have h1 := rpfRealEval_emptyPair
    rw [← contiguousEmptyPairs_one] at h1
    rw [← contiguousEmptyPairs_one, ← contiguousEmptyPairs_add, h1, mul_one,
      show 1 + k = k + 1 by omega] at h
    simp [h]

theorem rpfRealEval_contiguousEmptyPairs_two :
    rpfRealEval (contiguousEmptyPairs 2) = -1 := by simp

@[simp] theorem rpfRealEval_nest (d : DyckWord) :
    rpfRealEval d.nest = (2 : ℝ) ^ rpfRealEval d := by
  by_cases hd : d = 0
  · subst hd; simp [← emptyPair_def]
  · have hlast : (dyckChunks d.nest).getLast (by simp) ≠ emptyPair := by
      simp only [dyckChunks_nest, List.getLast_singleton]
      intro h; exact hd (by simpa [emptyPair_def] using congrArg DyckWord.insidePart h)
    have hbase : rpfRatBasePart d.nest = d.nest := by
      simpa using rpfRatBasePart_add_contiguousEmptyPairs DyckWord.nest_ne_zero hlast 0
    have htec : trailingEmptyCount d.nest = 0 := by
      simpa using trailingEmptyCount_add_contiguousEmptyPairs DyckWord.nest_ne_zero hlast 0
    rw [rpfRealEval_prod_eq_of_base DyckWord.nest_ne_zero hbase, htec, pow_zero, one_mul,
      prod_fin_one_real (by simp)]
    simp

/-- Evaluation of a nonempty sum of nested chunks whose last chunk is not `()`. -/
theorem rpfRealEval_sum_nest {α : Type*} (xs : List α) (f : α → DyckWord) (hne : xs ≠ [])
    (hlast : f (xs.getLast hne) ≠ 0) :
    rpfRealEval (xs.map fun a ↦ (f a).nest).sum =
      ∏ i : Fin xs.length, (Nat.nth Nat.Prime i.1 : ℝ) ^ rpfRealEval (f xs[i]) := by
  set u := (xs.map fun a ↦ (f a).nest).sum
  have hchunks : dyckChunks u = xs.map fun a ↦ (f a).nest := dyckChunks_sum_nest xs f
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have h1 := congrArg dyckChunks h0
    rw [hchunks, dyckChunks_zero] at h1; exact hne (List.map_eq_nil_iff.mp h1)
  have hlast_u : (dyckChunks u).getLast (by simpa using hu_ne) ≠ emptyPair := by
    rw [List.getLast_eq_getElem]; simp only [hchunks, List.length_map, List.getElem_map]
    intro heq
    have h1 := congrArg DyckWord.insidePart heq
    simp only [DyckWord.insidePart_nest, emptyPair_def] at h1
    rw [List.getLast_eq_getElem] at hlast; exact hlast h1
  have hbase : rpfRatBasePart u = u := by
    simpa using rpfRatBasePart_add_contiguousEmptyPairs hu_ne hlast_u 0
  have htec : trailingEmptyCount u = 0 := by
    simpa using trailingEmptyCount_add_contiguousEmptyPairs hu_ne hlast_u 0
  rw [rpfRealEval_prod_eq_of_base hu_ne hbase, htec, pow_zero, one_mul]
  exact prod_fin_eq_len_eq_real (by simp [hchunks]) _ _ fun i hi ↦ by simp [hchunks]

/-- `rpfRealEval ratCounterexampleWord` equals `√2`. -/
theorem rpfRealEval_ratCounterexampleWord :
    rpfRealEval ratCounterexampleWord = Real.sqrt 2 := by
  rw [ratCounterexampleWord_def, rpfRealEval_nest, rpfRealEval_nest,
    rpfRealEval_contiguousEmptyPairs_two, Real.rpow_neg_one, Real.sqrt_eq_rpow, one_div]

/-- `rpfRealEval ratCounterexampleWord` is irrational. -/
theorem irrational_rpfRealEval_ratCounterexampleWord :
    Irrational (rpfRealEval ratCounterexampleWord) := by
  rw [rpfRealEval_ratCounterexampleWord]; exact irrational_sqrt_two

/-- `ratCounterexampleWord` does not evaluate to any rational number under `rpfRealEval`. -/
theorem not_exists_rat_eq_rpfRealEval_ratCounterexampleWord :
    ¬ ∃ q : ℚ, rpfRealEval ratCounterexampleWord = (q : ℝ) := by
  rintro ⟨q, hq⟩; exact irrational_rpfRealEval_ratCounterexampleWord.ne_rat q hq

/-- There exist words in `stdQuasiMinRPFLang` whose `rpfRealEval` value is irrational, refuting the
`ℚ`-codomain claim in `RPFs.tex` `v1` Definitions 3.12–3.13 (`v4` widened the codomain to `𝕊`). -/
theorem not_forall_stdQuasiMinRPFLang_rational_eval :
    ¬ ∀ d : DyckWord, d.toList ∈ stdQuasiMinRPFLang → ∃ q : ℚ, rpfRealEval d = (q : ℝ) :=
  fun h ↦ not_exists_rat_eq_rpfRealEval_ratCounterexampleWord
    (h ratCounterexampleWord ratCounterexampleWord_mem_stdQuasiMinRPFLang)

/-! ### Left-inverse theorem, `v1` Proposition 1 disproof + repair, and `v1` `RPF_{ℚ_{r_min}}` -/

private lemma prod_fin_eq_prod_range_real (n : ℕ) (f : ℕ → ℝ) :
    (∏ i : Fin n, f i.1) = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [Fin.prod_univ_castSucc, Finset.prod_range_succ, ih]

private lemma rpfRealEval_rpfRatSpellWord_aux :
    ∀ k : ℕ, ∀ q : ℚ, ratSpellMeasure q = k → rpfRealEval (rpfRatSpellWord q) = (q : ℝ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro q hk
    rcases lt_trichotomy q 0 with hneg | rfl | hpos
    · have hih := ih _ (hk ▸ ratSpellMeasure_abs_lt hneg.ne (by linarith) hneg) |q| rfl
      have hne_abs : rpfRatSpellWord |q| ≠ 0 :=
        (rpfRatSpellWord_eq_zero_iff |q|).not.mpr (abs_ne_zero.mpr hneg.ne)
      rw [rpfRatSpellWord_of_neg hneg, rpfRealEval_add_emptyPair hne_abs, hih, abs_of_neg hneg,
        Rat.cast_neg, neg_neg]
    · simp
    · by_cases h1 : q = 1
      · subst h1; simp
      · have hq1 : |q| ≠ 1 := by rwa [abs_of_pos hpos]
        have hm := ratMaxPrimeCount_pos_of_abs_ne_one hpos.ne' hq1
        have hne_r : List.range (ratMaxPrimeCount q) ≠ [] := by simp [hm.ne']
        have hlast_ne : rpfRatSpellWord (padicValRat (Nat.nth Nat.Prime
            ((List.range (ratMaxPrimeCount q)).getLast hne_r)) q : ℚ) ≠ 0 := by
          rw [List.getLast_eq_getElem]
          simp only [List.length_range, List.getElem_range, ne_eq, rpfRatSpellWord_eq_zero_iff,
            Int.cast_eq_zero]
          exact last_padicValRat_ne_zero hpos.ne' hq1
        rw [rpfRatSpellWord_of_pos_ne_one hpos h1, rpfRealEval_sum_nest _ _ hne_r hlast_ne]
        have hterm : ∀ i : Fin (List.range (ratMaxPrimeCount q)).length,
            (Nat.nth Nat.Prime i.1 : ℝ) ^ rpfRealEval (rpfRatSpellWord (padicValRat
              (Nat.nth Nat.Prime (List.range (ratMaxPrimeCount q))[i]) q : ℚ)) =
            (((Nat.nth Nat.Prime i.1 : ℚ) ^
              padicValRat (Nat.nth Nat.Prime i.1) q : ℚ) : ℝ) := fun i ↦ by
          have hget : (List.range (ratMaxPrimeCount q))[i] = i.1 := List.getElem_range _
          have hmeas := hk ▸ ratSpellMeasure_padicValRat_lt hpos.ne' h1 (not_lt.mpr hpos.le) i.1
          rw [hget, ih _ hmeas _ rfl, Rat.cast_intCast, Real.rpow_intCast,
            Rat.cast_zpow, Rat.cast_natCast]
        simp_rw [hterm]
        have hfin : (∏ i : Fin (List.range (ratMaxPrimeCount q)).length,
              (((Nat.nth Nat.Prime i.1 : ℚ) ^
                padicValRat (Nat.nth Nat.Prime i.1) q : ℚ) : ℝ)) =
            ∏ i : Fin (ratMaxPrimeCount q),
              (((Nat.nth Nat.Prime i.1 : ℚ) ^
                padicValRat (Nat.nth Nat.Prime i.1) q : ℚ) : ℝ) :=
          prod_fin_eq_len_eq_real List.length_range _ _ fun _ _ ↦ rfl
        have hpr := prod_fin_eq_prod_range_real (ratMaxPrimeCount q)
          fun i ↦ (((Nat.nth Nat.Prime i : ℚ) ^ padicValRat (Nat.nth Nat.Prime i) q : ℚ) : ℝ)
        rw [hfin, hpr, ← Rat.cast_prod,
          prod_nthPrime_zpow_padicValRat hpos.ne', abs_of_pos hpos]

/-- Evaluating `rpfRatSpellWord q` under `rpfRealEval` recovers `(q : ℝ)` for every `q : ℚ`. -/
@[simp] theorem rpfRealEval_rpfRatSpellWord (q : ℚ) :
    rpfRealEval (rpfRatSpellWord q) = (q : ℝ) :=
  rpfRealEval_rpfRatSpellWord_aux (ratSpellMeasure q) q rfl

/-- Worked evaluation example (`RPFs.tex` Section 3.3, `L1535`):
`rpfRealEval ((())((())())()) = -2 / 9`. -/
theorem rpfRealEval_neg_two_ninths_word :
    rpfRealEval (emptyPair.nest + (emptyPair.nest + emptyPair).nest + emptyPair) =
      (-2 / 9 : ℝ) := by
  rw [← rpfRatSpellWord_neg_two_ninths, rpfRealEval_rpfRatSpellWord]; norm_num

/-- On `stdMinNatRPFLang`, `rpfRealEval d` agrees with `(rpfNatEval d : ℝ)`. -/
theorem rpfRealEval_of_mem_stdMinNatRPFLang {d : DyckWord}
    (hd : d.toList ∈ stdMinNatRPFLang) : rpfRealEval d = (rpfNatEval d : ℝ) := by
  obtain ⟨n, hn⟩ := (mem_stdMinNatRPFLang_iff d.toList).mp hd
  have h1 : rpfRealEval (rpfNatSpellWord n) = (n : ℝ) := by
    rw [← rpfRatSpellWord_natCast, rpfRealEval_rpfRatSpellWord]; simp
  rw [DyckWord.ext hn.symm, h1, rpfNatEval_rpfNatSpellWord]

/-- `rpfRatSpellWord` is injective on `ℚ`. -/
theorem rpfRatSpellWord_injective : Function.Injective rpfRatSpellWord := fun _ _ hab ↦ by
  have h := congrArg rpfRealEval hab
  rwa [rpfRealEval_rpfRatSpellWord, rpfRealEval_rpfRatSpellWord, Rat.cast_inj] at h

/-- `ratCounterexampleWord = ((()()))` does not belong to `stdMinRatRPFLang`. -/
theorem ratCounterexampleWord_notMem_stdMinRatRPFLang :
    ratCounterexampleWord.toList ∉ stdMinRatRPFLang := by
  rintro ⟨q, hq⟩
  exact not_exists_rat_eq_rpfRealEval_ratCounterexampleWord
    ⟨q, by rw [DyckWord.ext hq.symm, rpfRealEval_rpfRatSpellWord]⟩

/-- Disproof of `RPFs.tex` `v1` Proposition 1 `(ii) ↔ (i)/(iii)` (`v4` decoupled
`prp:AltStandardQuasiminimalRationalLanguage` from `range γ`):
`stdMinRatRPFLang < stdQuasiMinRPFLang`. -/
theorem stdMinRatRPFLang_ssubset_stdQuasiMinRPFLang :
    stdMinRatRPFLang < stdQuasiMinRPFLang :=
  lt_of_le_of_ne stdMinRatRPFLang_le_stdQuasiMinRPFLang fun heq ↦
    ratCounterexampleWord_notMem_stdMinRatRPFLang
      (heq ▸ ratCounterexampleWord_mem_stdQuasiMinRPFLang)

/-- Exact non-numerical structural repair of `RPFs.tex` `v1` Proposition 1 characterizing
`stdMinRatRPFLang`. -/
theorem toList_mem_stdMinRatRPFLang_iff_chunks (d : DyckWord) :
    d.toList ∈ stdMinRatRPFLang ↔
      d = 0 ∨ d = emptyPair ∨ d = contiguousEmptyPairs 2 ∨
        ∃ u : DyckWord, u ≠ 0 ∧ (d = u ∨ d = u + emptyPair) ∧
          (∃ hne : dyckChunks u ≠ [], (dyckChunks u).getLast hne ≠ emptyPair) ∧
          ∀ c ∈ dyckChunks u, c.insidePart.toList ∈ stdMinIntRPFLang := by
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq⟩
    have hd : d = rpfRatSpellWord q := DyckWord.ext hq.symm
    subst hd
    rcases eq_or_ne q 0 with rfl | hq0
    · exact Or.inl rpfRatSpellWord_zero
    · rcases eq_or_ne q 1 with rfl | hq1
      · exact Or.inr (Or.inl rpfRatSpellWord_one)
      · rcases eq_or_ne q (-1) with rfl | hqm1
        · exact Or.inr (Or.inr (Or.inl rpfRatSpellWord_neg_one))
        · have habs_ne1 : |q| ≠ 1 := fun h1 ↦ by
            rcases abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp h1 with rfl | rfl <;> contradiction
          refine Or.inr (Or.inr (Or.inr ⟨rpfRatSpellWord |q|, ?_, ?_, ?_, fun c hc ↦ ?_⟩))
          · exact (rpfRatSpellWord_eq_zero_iff |q|).not.mpr (abs_ne_zero.mpr hq0)
          · rcases lt_or_gt_of_ne hq0 with hneg | hpos
            · right; rw [rpfRatSpellWord_of_neg hneg]
            · left; rw [abs_of_pos hpos]
          · exact rpfRatSpellWord_last_chunk_ne_empty (abs_pos.mpr hq0) habs_ne1
          · rw [rpfRatSpellWord_of_pos_ne_one (abs_pos.mpr hq0) habs_ne1, dyckChunks_sum_nest,
              List.mem_map] at hc
            rcases hc with ⟨i, _, rfl⟩; rw [DyckWord.insidePart_nest]
            exact ⟨padicValRat (Nat.nth Nat.Prime i) |q|, rfl⟩
  · rintro (rfl | rfl | rfl | ⟨u, hu_ne, hd_eq, ⟨hne, hlast⟩, hc_int⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
    · have hex : ∀ c ∈ dyckChunks u, ∃ z : ℤ, (rpfRatSpellWord (z : ℚ)).toList =
          c.insidePart.toList := fun c hc ↦ (mem_stdMinIntRPFLang_iff _).mp (hc_int c hc)
      choose f hf using hex
      set exps : List ℤ := (dyckChunks u).attach.map fun ⟨c, hc⟩ ↦ f c hc
      have hne_exps : exps ≠ [] := by simpa [exps] using hne
      have hlast_exps : exps.getLast hne_exps ≠ 0 := fun h0 ↦ by
        have hlen_pos : 0 < (dyckChunks u).length := List.length_pos_iff.mpr hne
        have hlen_exps : exps.length = (dyckChunks u).length := by simp [exps]
        rw [List.getLast_eq_getElem] at h0
        have hget : exps[exps.length - 1]'(Nat.sub_lt (by omega) one_pos) =
            f ((dyckChunks u)[(dyckChunks u).length - 1]'(Nat.sub_lt hlen_pos one_pos))
              (List.getElem_mem _) := by simp [exps]
        rw [h0] at hget
        have h1 := hf _ (List.getElem_mem (Nat.sub_lt hlen_pos one_pos))
        rw [← hget, Int.cast_zero, rpfRatSpellWord_zero] at h1
        apply hlast; rw [List.getLast_eq_getElem]
        conv_lhs => rw [chunk_eq_insidePart_nest (List.getElem_mem (Nat.sub_lt hlen_pos one_pos))]
        rw [DyckWord.ext h1.symm, emptyPair_def]
      set q_pos : ℚ := ∏ i : Fin exps.length, (Nat.nth Nat.Prime i.1 : ℚ) ^ exps[i]
      have hq_pos : 0 < q_pos :=
        Finset.prod_pos fun i _ ↦ zpow_pos (Nat.cast_pos.mpr (Nat.prime_nth_prime i.1).pos) _
      have hu_spell : rpfRatSpellWord q_pos = u := by
        rw [rpfRatSpellWord_prod_nthPrime hne_exps hlast_exps]
        conv_rhs => rw [← dyckChunks_sum u]
        congr 1; refine List.ext_getElem (by simp [exps]) fun i hi1 hi2 ↦ ?_
        have hi : i < (dyckChunks u).length := by simpa using hi2
        have hci : (dyckChunks u)[i] ∈ dyckChunks u := List.getElem_mem hi
        have he_i : exps[i]'(by simpa [exps] using hi) = f (dyckChunks u)[i] hci := by simp [exps]
        simp only [List.getElem_map]
        rw [he_i, DyckWord.ext (hf _ hci)]; exact (chunk_eq_insidePart_nest hci).symm
      rcases hd_eq with rfl | rfl
      · exact ⟨q_pos, by dsimp; rw [hu_spell]⟩
      · refine ⟨-q_pos, ?_⟩
        dsimp; rw [rpfRatSpellWord_of_neg (neg_lt_zero.mpr hq_pos), abs_neg, abs_of_pos hq_pos,
          hu_spell]

/-- Standard minimal RPF rational spelling function `γ_{ℚ_r} : ℚ → stdMinRatRPFLang`. -/
noncomputable def rpfRatSpell (q : ℚ) : { w : List DyckStep // w ∈ stdMinRatRPFLang } :=
  ⟨(rpfRatSpellWord q).toList, rpfRatSpellWord_mem_stdMinRatRPFLang q⟩

theorem rpfRatSpell_def (q : ℚ) :
    rpfRatSpell q = ⟨(rpfRatSpellWord q).toList, rpfRatSpellWord_mem_stdMinRatRPFLang q⟩ := by rfl

@[simp] theorem rpfRatSpell_coe (q : ℚ) :
    (rpfRatSpell q : List DyckStep) = (rpfRatSpellWord q).toList := by rfl

theorem rpfRatSpell_surjective : Function.Surjective rpfRatSpell := by
  rintro ⟨w, ⟨q, rfl⟩⟩; exact ⟨q, rfl⟩

theorem rpfRatSpell_injective : Function.Injective rpfRatSpell := fun _ _ hab ↦
  rpfRatSpellWord_injective (DyckWord.ext (congrArg Subtype.val hab))

theorem rpfRatSpell_bijective : Function.Bijective rpfRatSpell :=
  ⟨rpfRatSpell_injective, rpfRatSpell_surjective⟩

/-- The repaired standard minimal RPF rational evaluation function
`α_{ℚ_{r_min}} : stdMinRatRPFLang → ℚ`. -/
noncomputable def rpfRatEvalMin (w : { w : List DyckStep // w ∈ stdMinRatRPFLang }) : ℚ :=
  Classical.choose ((mem_stdMinRatRPFLang_iff w.1).mp w.2)

theorem rpfRatEvalMin_def (w : { w : List DyckStep // w ∈ stdMinRatRPFLang }) :
    rpfRatEvalMin w = Classical.choose ((mem_stdMinRatRPFLang_iff w.1).mp w.2) := by rfl

/-- Every word `w ∈ stdMinRatRPFLang` with underlying `d : DyckWord` satisfies
`(rpfRatEvalMin w : ℝ) = rpfRealEval d`. -/
theorem coe_rpfRatEvalMin_eq_rpfRealEval (w : { w : List DyckStep // w ∈ stdMinRatRPFLang })
    {d : DyckWord} (hd : d.toList = w.1) :
    (rpfRatEvalMin w : ℝ) = rpfRealEval d := by
  have hspec := Classical.choose_spec ((mem_stdMinRatRPFLang_iff w.1).mp w.2)
  rw [rpfRatEvalMin_def, DyckWord.ext (hd.trans hspec.symm), rpfRealEval_rpfRatSpellWord]

@[simp] theorem rpfRatEvalMin_rpfRatSpell (q : ℚ) : rpfRatEvalMin (rpfRatSpell q) = q :=
  rpfRatSpellWord_injective (DyckWord.ext (Classical.choose_spec
    ((mem_stdMinRatRPFLang_iff (rpfRatSpell q).1).mp (rpfRatSpell q).2)))

@[simp] theorem rpfRatSpell_rpfRatEvalMin (w : { w : List DyckStep // w ∈ stdMinRatRPFLang }) :
    rpfRatSpell (rpfRatEvalMin w) = w :=
  Subtype.ext (Classical.choose_spec ((mem_stdMinRatRPFLang_iff w.1).mp w.2))

theorem rpfRatEvalMin_bijective : Function.Bijective rpfRatEvalMin :=
  ⟨fun _ _ hab ↦ by simpa using congrArg rpfRatSpell hab,
   fun q ↦ ⟨rpfRatSpell q, rpfRatEvalMin_rpfRatSpell q⟩⟩

/-- Mutual-inverse equivalence `ℚ ≃ stdMinRatRPFLang` pairing `rpfRatSpell` and `rpfRatEvalMin`.
-/
noncomputable def rpfRatEquiv : ℚ ≃ { w : List DyckStep // w ∈ stdMinRatRPFLang } where
  toFun := rpfRatSpell
  invFun := rpfRatEvalMin
  left_inv := rpfRatEvalMin_rpfRatSpell
  right_inv := rpfRatSpell_rpfRatEvalMin

@[simp] theorem rpfRatEquiv_apply (q : ℚ) : rpfRatEquiv q = rpfRatSpell q := by rfl
@[simp] theorem rpfRatEquiv_symm_apply (w : { w : List DyckStep // w ∈ stdMinRatRPFLang }) :
    rpfRatEquiv.symm w = rpfRatEvalMin w := by rfl

/-- The repaired standard minimal RPF rational interpretation `RPF_{ℚ_{r_min}}` over
`stdMinRatRPFLang`. -/
noncomputable def stdMinimalRatInterp : Interpretation DyckStep ℚ where
  lang := stdMinRatRPFLang
  eval := rpfRatEvalMin
  surjective := rpfRatEvalMin_bijective.2

@[simp] theorem stdMinimalRatInterp_lang : stdMinimalRatInterp.lang = stdMinRatRPFLang := by rfl

@[simp] theorem stdMinimalRatInterp_eval_apply
    (w : { w : List DyckStep // w ∈ stdMinimalRatInterp.lang }) :
    stdMinimalRatInterp.eval w = rpfRatEvalMin ⟨w.1, stdMinimalRatInterp_lang ▸ w.2⟩ := by rfl

theorem stdMinimalRatInterp_isMinimal : stdMinimalRatInterp.IsMinimal := by
  rw [Interpretation.isMinimal_iff]; exact rpfRatEvalMin_bijective

theorem stdMinimalRatInterp_isNumeralSystem : stdMinimalRatInterp.IsNumeralSystem :=
  stdMinimalRatInterp.isNumeralSystem_of_charZero

/-! ### `v1` Theorem 3.1: Finite-length minimal representations of all rationals -/

/-- Prime exponent sequence `c_i` in the reduced fraction `t / u` (`v1` `RPFs.tex` Theorem 3.1
proof). -/
noncomputable def reducedRatExp (t u i : ℕ) : ℤ :=
  if (Nat.nth Nat.Prime i) ∣ t then (t.factorization (Nat.nth Nat.Prime i) : ℤ)
  else if (Nat.nth Nat.Prime i) ∣ u then -(u.factorization (Nat.nth Nat.Prime i) : ℤ)
  else 0

theorem reducedRatExp_def (t u i : ℕ) :
    reducedRatExp t u i =
      if (Nat.nth Nat.Prime i) ∣ t then (t.factorization (Nat.nth Nat.Prime i) : ℤ)
      else if (Nat.nth Nat.Prime i) ∣ u then -(u.factorization (Nat.nth Nat.Prime i) : ℤ)
      else 0 := by rfl

private lemma padicValRat_natCast_eq (p : ℕ) (hp : p.Prime) (n : ℕ) :
    padicValRat p (n : ℚ) = (n.factorization p : ℤ) := by
  rw [padicValRat_eq_factorization_sub p hp (n : ℚ), show (n : ℚ).num.natAbs = n by simp,
    Rat.den_natCast, Nat.factorization_one]; simp

/-- For positive coprime `t u : ℕ`, `reducedRatExp t u i = padicValRat (Nat.nth Nat.Prime i)
((t : ℚ) / (u : ℚ))`. -/
theorem reducedRatExp_eq_padicValRat {t u : ℕ} (ht : 0 < t) (hu : 0 < u)
    (hcop : Nat.Coprime t u) (i : ℕ) :
    reducedRatExp t u i = padicValRat (Nat.nth Nat.Prime i) ((t : ℚ) / (u : ℚ)) := by
  have hp : (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime i
  let _ : Fact (Nat.nth Nat.Prime i).Prime := ⟨hp⟩
  rw [padicValRat.div (Nat.cast_ne_zero.mpr ht.ne') (Nat.cast_ne_zero.mpr hu.ne'),
    padicValRat_natCast_eq _ hp t, padicValRat_natCast_eq _ hp u, reducedRatExp_def]
  split_ifs with hdt hdu
  · have hndu : ¬ Nat.nth Nat.Prime i ∣ u := fun hdu ↦ hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hdt hdu)
    simp [Nat.factorization_eq_zero_of_not_dvd hndu]
  · simp [Nat.factorization_eq_zero_of_not_dvd hdt]
  · simp [Nat.factorization_eq_zero_of_not_dvd hdt, Nat.factorization_eq_zero_of_not_dvd hdu]

private lemma ratMaxPrimeCount_div_of_coprime {t u : ℕ} (hu : 0 < u) (hcop : Nat.Coprime t u) :
    ratMaxPrimeCount ((t : ℚ) / (u : ℚ)) = max (maxPrimeCount t) (maxPrimeCount u) := by
  set q := (t : ℚ) / (u : ℚ)
  have hmul : q.num * (u : ℤ) = (t : ℤ) * (q.den : ℤ) := by
    exact_mod_cast (div_eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz)
      (Nat.cast_ne_zero.mpr hu.ne')).mp (Rat.num_div_den q)
  have habs_eq : q.num.natAbs * u = t * q.den := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hmul
  have hden_eq : q.den = u := Nat.dvd_antisymm
    (q.reduced.symm.dvd_of_dvd_mul_left ⟨t, by linarith⟩)
    (hcop.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by linarith⟩)
  have hnum_abs_eq : q.num.natAbs = t := Nat.eq_of_mul_eq_mul_right hu (hden_eq ▸ habs_eq)
  rw [ratMaxPrimeCount_def, hnum_abs_eq, hden_eq]

/-- Reduced-fraction prime-power product identity (`v1` `RPFs.tex` Theorem 3.1 proof). -/
theorem div_eq_prod_nthPrime_reducedRatExp {t u : ℕ} (ht : 0 < t) (hu : 0 < u)
    (hcop : Nat.Coprime t u) :
    (t : ℚ) / (u : ℚ) =
      ∏ i ∈ Finset.range (max (maxPrimeCount t) (maxPrimeCount u)),
        (Nat.nth Nat.Prime i : ℚ) ^ reducedRatExp t u i := by
  set q := (t : ℚ) / (u : ℚ)
  have hq_pos : 0 < q := div_pos (Nat.cast_pos.mpr ht) (Nat.cast_pos.mpr hu)
  calc q = |q| := (abs_of_pos hq_pos).symm
    _ = ∏ i ∈ Finset.range (ratMaxPrimeCount q),
          (Nat.nth Nat.Prime i : ℚ) ^ padicValRat (Nat.nth Nat.Prime i) q :=
        (prod_nthPrime_zpow_padicValRat hq_pos.ne').symm
    _ = ∏ i ∈ Finset.range (max (maxPrimeCount t) (maxPrimeCount u)),
          (Nat.nth Nat.Prime i : ℚ) ^ reducedRatExp t u i := by
        rw [ratMaxPrimeCount_div_of_coprime hu hcop]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [reducedRatExp_eq_padicValRat ht hu hcop i]

/-- Explicit reduced-fraction spelling formula from `v1` Theorem 3.1 (`RPFs.tex` `v4`
Section 3.1–3.2, `def:PrimeFactorizationOfRationalNumber`–`def:MostSignificantPrimeBase`). -/
theorem rpfRatSpellWord_div_of_ne_one {t u : ℕ} (ht : 0 < t) (hu : 0 < u)
    (hcop : Nat.Coprime t u) (hne1 : (t : ℚ) / (u : ℚ) ≠ 1) :
    rpfRatSpellWord ((t : ℚ) / (u : ℚ)) =
      ((List.range (max (maxPrimeCount t) (maxPrimeCount u))).map fun i ↦
        (rpfRatSpellWord (reducedRatExp t u i : ℚ)).nest).sum := by
  have hq_pos : 0 < (t : ℚ) / (u : ℚ) := div_pos (Nat.cast_pos.mpr ht) (Nat.cast_pos.mpr hu)
  rw [rpfRatSpellWord_of_pos_ne_one hq_pos hne1, ratMaxPrimeCount_div_of_coprime hu hcop]
  congr 1; refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [reducedRatExp_eq_padicValRat ht hu hcop i]

/-- `v1` Theorem 3.1 (`v1` `RPFs.tex` `thm:RationalRPFMinWordsFiniteLength`; omitted in `v4`, where
Theorem 3.1 is `thm:DrQmin_is_proper_subset_of_D`): every rational number `q : ℚ` has a unique
finite-length representation in `stdMinimalRatInterp`. -/
theorem exists_unique_stdMinimalRatInterp_repr (q : ℚ) :
    ∃! w : { w : List DyckStep // w ∈ stdMinimalRatInterp.lang },
      stdMinimalRatInterp.Represents w q := by
  refine ⟨⟨(rpfRatSpell q).1, stdMinimalRatInterp_lang.symm ▸ (rpfRatSpell q).2⟩, ?_,
    fun w hw ↦ ?_⟩
  · dsimp only; rw [Interpretation.represents_iff, stdMinimalRatInterp_eval_apply]
    exact rpfRatEvalMin_rpfRatSpell q
  · dsimp only at hw; rw [Interpretation.represents_iff, stdMinimalRatInterp_eval_apply] at hw
    have h := congrArg rpfRatSpell hw
    rw [rpfRatSpell_rpfRatEvalMin] at h
    exact Subtype.ext (congrArg Subtype.val h)

end Papers.arxiv_2102_02777
