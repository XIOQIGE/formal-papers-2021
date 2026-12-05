module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arinta Auza, Troy Lee, "On the query
   complexity of connectivity with global queries", arXiv:2109.02115,
   https://arxiv.org/abs/2109.02115. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02115.Defs
public import CslibFrontier.Probability.IID
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sampling with replacement and non-adaptive group testing (Section 4 of Auza–Lee)

Unconditional proofs (under standard Lean axioms) of:
1. Elementary multiplicative Chernoff bounds for i.i.d. Bernoulli sums (`iid_bern_tail_le`,
   `iid_bern_lower_tail_le`) and exact OR-query zero probability (`iid_bern_orQuery_false`).
2. **Lemma 4 (`lem:sample`, [LSZ21, Lemma 8])**: Sampling with replacement preserves row weights
   within `[1, 64 ln(k / δ)]`.
3. **Theorem 7 (`thm:cgt`, [BDKS17, Theorem 2])**: Non-adaptive randomized group testing via
   i.i.d. Bernoulli matrices and COMP decoding using $O(d(\log n + \log(1/\delta)))$ tests.

## Main definitions

* `Papers.arxiv_2109_02115.hammingWeight`: Hamming weight $|x|$ of $x \in \{0, 1\}^n$.
* `Papers.arxiv_2109_02115.orQuery`: OR query $\bigvee_{i \in S} x_i$.
* `Papers.arxiv_2109_02115.bernPMF`: Bernoulli($p$) distribution on `Bool`.
* `Papers.arxiv_2109_02115.cgtOutcome`, `compDecode`, `cgtTests`, `cgtMatrixDist`: COMP
  non-adaptive group testing matrix distribution and decoder.

## Main results

* `Papers.arxiv_2109_02115.lem_sample`, `lem_sample_ceil`: Lemma 4 (`lem:sample`).
* `Papers.arxiv_2109_02115.thm_cgt`: Theorem 7 (`thm:cgt`).

## References

* Arinta Auza, Troy Lee, *On the query complexity of connectivity with global queries*,
  `arXiv:2109.02115` (2021), Section 4.
* T. Lee, M. Santha, S. Zhang, *Quantum algorithms for graph problems with cut queries*,
  SODA 2021, Lemma 8.
* N. H. Bshouty, N. Diab, S. R. Kawar, R. J. Shahla, *Non-adaptive randomized algorithm for
  group testing*, ALT 2017, Theorem 2.
-/

public section

namespace Papers.arxiv_2109_02115

open Finset Cslib.Probability
open scoped ENNReal

/-! ### Hamming weight, OR queries, and Bernoulli PMFs -/

/-- Hamming weight $|x|$ of a Boolean string $x \in \{0, 1\}^n$. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

theorem hammingWeight_eq_card {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = (Finset.univ.filter fun i : Fin n => x i = true).card := by
  rfl

theorem hammingWeight_le {n : ℕ} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  calc hammingWeight x ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := Finset.card_fin n

theorem hammingWeight_eq_zero_iff {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = 0 ↔ ∀ i : Fin n, x i = false := by
  simp only [hammingWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, Bool.not_eq_true]

/-- OR query on $x \in \{0, 1\}^n$ with query subset $S \in \{0, 1\}^n$: returns
$\bigvee_{i : S_i = 1} x_i$. -/
def orQuery {n : ℕ} (x : Fin n → Bool) (S : Fin n → Bool) : Bool :=
  decide (∃ i : Fin n, S i = true ∧ x i = true)

theorem orQuery_apply {n : ℕ} (x S : Fin n → Bool) :
    orQuery x S = decide (∃ i : Fin n, S i = true ∧ x i = true) := by
  rfl

theorem orQuery_eq_true_iff {n : ℕ} (x S : Fin n → Bool) :
    orQuery x S = true ↔ ∃ i : Fin n, S i = true ∧ x i = true := by
  simp [orQuery]

theorem orQuery_eq_false_iff {n : ℕ} (x S : Fin n → Bool) :
    orQuery x S = false ↔ ∀ i : Fin n, x i = true → S i = false := by
  rw [← Bool.not_eq_true, orQuery_eq_true_iff]
  push Not
  constructor
  · intro h i hxi
    exact Bool.eq_false_iff.mpr fun hSi => h i hSi hxi
  · intro h i hSi hxi
    have := h i hxi
    rw [hSi] at this
    exact Bool.noConfusion this

/-- Bernoulli distribution on `Bool` with `Pr[true] = p` for `0 ≤ p ≤ 1`. -/
noncomputable def bernPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  ⟨fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p), by
    have hsum : HasSum (fun b : Bool => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p))
        (∑ b : Bool, if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) :=
      hasSum_fintype _
    have heq : (∑ b : Bool, if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) = 1 := by
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]
    exact heq ▸ hsum⟩

theorem bernPMF_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernPMF p hp0 hp1 true = ENNReal.ofReal p := by
  rfl

theorem bernPMF_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernPMF p hp0 hp1 false = ENNReal.ofReal (1 - p) := by
  rfl

/-! ### Multiplicative Chernoff bounds for i.i.d. Bernoulli sums -/

/-- Exact MGF of an i.i.d. Bernoulli(`p`) sum over `Fin m`:
`∑ v, Pr[v] * t ^ |v| = (1 - p + p * t)^m`. -/
theorem sum_iid_bern_pow {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    ∑ v : Fin m → Bool,
      ((PMF.iid (bernPMF p hp0 hp1) m v).toReal) * t ^ (hammingWeight v) =
    (1 - p + p * t) ^ m := by
  have hwt : ∀ v : Fin m → Bool,
      ((PMF.iid (bernPMF p hp0 hp1) m v).toReal) * t ^ (hammingWeight v) =
        ∏ i : Fin m, (if v i then p * t else 1 - p) := by
    intro v
    rw [PMF.iid_apply]
    have hprod_toReal :
        (∏ i : Fin m, bernPMF p hp0 hp1 (v i)).toReal =
          ∏ i : Fin m, (if v i then p else 1 - p) := by
      rw [ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases hvi : v i
      · simp [bernPMF_false, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
      · simp [bernPMF_true, ENNReal.toReal_ofReal hp0]
    have hpow : t ^ hammingWeight v = ∏ i : Fin m, (if v i then t else 1) := by
      simp only [hammingWeight, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
    rw [hprod_toReal, hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases v i <;> simp
  simp_rw [hwt]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b = true then p * t else 1 - p)]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Finset.prod_const,
    Finset.card_fin]
  congr 1
  ring

/-- **Chernoff upper tail bound** for `X ~ Binomial(m, p)`:
for any `t ≥ 1` and threshold `M : ℝ`,
`Pr[X ≥ M] ≤ t^(-M) * (1 - p + p * t)^m`. -/
theorem iid_bern_tail_le {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {t : ℝ} (ht : 1 ≤ t) (M : ℝ) :
    ((PMF.iid (bernPMF p hp0 hp1) m).toOuterMeasure
      {v : Fin m → Bool | M ≤ (hammingWeight v : ℝ)}).toReal ≤
    t ^ (-M) * (1 - p + p * t) ^ m := by
  classical
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have h1 : t ^ M * (∑ v : Fin m → Bool,
      if M ≤ (hammingWeight v : ℝ) then (PMF.iid (bernPMF p hp0 hp1) m v).toReal else 0) ≤
      (1 - p + p * t) ^ m := by
    rw [Finset.mul_sum, ← sum_iid_bern_pow hp0 hp1 t]
    refine Finset.sum_le_sum fun v _ => ?_
    split_ifs with hv
    · rw [mul_comm]
      have hpow : t ^ M ≤ t ^ (hammingWeight v) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le ht hv
      exact mul_le_mul_of_nonneg_left hpow ENNReal.toReal_nonneg
    · rw [mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (le_of_lt htpos) _)
  have htp : 0 < t ^ M := Real.rpow_pos_of_pos htpos M
  have hinv : t ^ (-M) = (t ^ M)⁻¹ := Real.rpow_neg (le_of_lt htpos) M
  rw [hinv, inv_mul_eq_div, le_div_iff₀ htp, mul_comm]
  exact h1

/-- **Chernoff lower tail bound** for `X ~ Binomial(m, p)`:
for `t ≥ 1` and threshold `M : ℝ`,
`Pr[X ≤ M] ≤ t^(-(m - M)) * (p + (1 - p) * t)^m`. -/
theorem iid_bern_lower_tail_le {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {t : ℝ} (ht : 1 ≤ t) (M : ℝ) :
    ((PMF.iid (bernPMF p hp0 hp1) m).toOuterMeasure
      {v : Fin m → Bool | (hammingWeight v : ℝ) ≤ M}).toReal ≤
    t ^ (-((m : ℝ) - M)) * (p + (1 - p) * t) ^ m := by
  have hmap : (PMF.iid (bernPMF p hp0 hp1) m).map (fun v i => !v i) =
      PMF.iid (bernPMF (1 - p) (sub_nonneg.mpr hp1) (by linarith)) m := by
    have hb : (bernPMF p hp0 hp1).map (!·) =
        bernPMF (1 - p) (sub_nonneg.mpr hp1) (by linarith) := by
      ext b
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      cases b <;> simp [bernPMF_true, bernPMF_false]
    rw [← PMF.iid_map (bernPMF p hp0 hp1) (!·) m, hb]
  have hwt_not : ∀ v : Fin m → Bool,
      hammingWeight (fun i => !v i) + hammingWeight v = m := by
    intro v
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun i => v i = true)
    have heq : (Finset.univ.filter fun i : Fin m => (!v i) = true) =
        (Finset.univ.filter fun i : Fin m => ¬ v i = true) := by
      ext i; cases v i <;> simp
    rw [hammingWeight, hammingWeight, heq]
    rw [Finset.card_fin] at h
    omega
  have hset : {v : Fin m → Bool | (hammingWeight v : ℝ) ≤ M} =
      (fun v i => !v i) ⁻¹' {w : Fin m → Bool | (m : ℝ) - M ≤ (hammingWeight w : ℝ)} := by
    ext v
    change (hammingWeight v : ℝ) ≤ M ↔ (m : ℝ) - M ≤ (hammingWeight (fun i => !v i) : ℝ)
    have hnat : ((hammingWeight (fun i => !v i) : ℝ) + (hammingWeight v : ℝ)) = (m : ℝ) := by
      exact_mod_cast hwt_not v
    constructor <;> intro h <;> linarith
  rw [hset, ← PMF.toOuterMeasure_map_apply, hmap]
  have htail := iid_bern_tail_le (m := m) (sub_nonneg.mpr hp1) (by linarith : 1 - p ≤ 1)
    ht ((m : ℝ) - M)
  have hsimp : 1 - (1 - p) + (1 - p) * t = p + (1 - p) * t := by ring
  rwa [hsimp] at htail

/-- Under `PMF.iid (bernPMF p) n`, `Pr[orQuery x S = false] = (1 - p)^|x|`. -/
theorem iid_bern_orQuery_false {n : ℕ} (x : Fin n → Bool) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((PMF.iid (bernPMF p hp0 hp1) n).map (orQuery x)) false =
      ENNReal.ofReal ((1 - p) ^ hammingWeight x) := by
  classical
  have hsum : ((PMF.iid (bernPMF p hp0 hp1) n).map (orQuery x)) false =
      ∑ S : Fin n → Bool, if orQuery x S = false then PMF.iid (bernPMF p hp0 hp1) n S else 0 := by
    rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases h : orQuery x S = false <;> simp [h, eq_comm]
  rw [hsum]
  have hprod : (∑ S : Fin n → Bool,
        if orQuery x S = false then PMF.iid (bernPMF p hp0 hp1) n S else 0) =
      ∏ i : Fin n, if x i = true then ENNReal.ofReal (1 - p) else 1 := by
    have hterm : ∀ S : Fin n → Bool,
        (if orQuery x S = false then PMF.iid (bernPMF p hp0 hp1) n S else 0) =
          ∏ i : Fin n, (if x i = true ∧ S i = true then 0 else bernPMF p hp0 hp1 (S i)) := by
      intro S
      rw [PMF.iid_apply]
      by_cases h : orQuery x S = false
      · simp only [h, ↓reduceIte]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hnot : ¬ (x i = true ∧ S i = true) := by
          rintro ⟨hxi, hSi⟩
          have := (orQuery_eq_false_iff x S).mp h i hxi
          rw [hSi] at this
          exact Bool.noConfusion this
        simp [hnot]
      · simp only [h]
        have htrue : orQuery x S = true := Bool.eq_true_of_not_eq_false h
        obtain ⟨i, hSi, hxi⟩ := (orQuery_eq_true_iff x S).mp htrue
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hxi, hSi])
    simp_rw [hterm]
    rw [← Fintype.prod_sum
      (fun (i : Fin n) (b : Bool) => if x i = true ∧ b = true then 0 else bernPMF p hp0 hp1 b)]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hxi : x i
    · simp only [Bool.false_eq_true, false_and, ↓reduceIte, Fintype.sum_bool,
        bernPMF_true, bernPMF_false]
      rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]
    · simp [bernPMF_false]
  rw [hprod]
  simp only [Finset.prod_ite, Finset.prod_const, one_pow, mul_one,
    ← ENNReal.ofReal_pow (sub_nonneg.mpr hp1)]
  rfl

/-! ### Lemma 4 (`lem:sample`, [LSZ21, Lemma 8]) -/

/-- Number of indices in a sample `R : Finset (Fin ℓ)` where `x` is `true`. -/
def restrictedWeight {ℓ : ℕ} (x : Fin ℓ → Bool) (R : Finset (Fin ℓ)) : ℕ :=
  (R.filter fun j => x j = true).card

theorem restrictedWeight_eq_card {ℓ : ℕ} (x : Fin ℓ → Bool) (R : Finset (Fin ℓ)) :
    restrictedWeight x R = (R.filter fun j => x j = true).card := by
  rfl

/-- Image set of `s` samples drawn with replacement from `Fin ℓ`. -/
def sampleSet {ℓ s : ℕ} (draws : Fin s → Fin ℓ) : Finset (Fin ℓ) :=
  Finset.univ.image draws

theorem mem_sampleSet_iff {ℓ s : ℕ} (draws : Fin s → Fin ℓ) (j : Fin ℓ) :
    j ∈ sampleSet draws ↔ ∃ r : Fin s, draws r = j := by
  simp [sampleSet]

/-- Number of hits (with multiplicity) of `x` in `s` draws `draws : Fin s → Fin ℓ`. -/
private def drawHitCount {ℓ s : ℕ} (x : Fin ℓ → Bool) (draws : Fin s → Fin ℓ) : ℕ :=
  (Finset.univ.filter fun r : Fin s => x (draws r) = true).card

private theorem restrictedWeight_sampleSet_le_drawHitCount {ℓ s : ℕ}
    (x : Fin ℓ → Bool) (draws : Fin s → Fin ℓ) :
    restrictedWeight x (sampleSet draws) ≤ drawHitCount x draws := by
  have hsub : (sampleSet draws).filter (fun j => x j = true) ⊆
      (Finset.univ.filter fun r : Fin s => x (draws r) = true).image draws := by
    intro j hj
    simp only [sampleSet, mem_filter, mem_image, mem_univ, true_and] at hj ⊢
    obtain ⟨⟨r, rfl⟩, hxr⟩ := hj
    exact ⟨r, hxr, rfl⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

private theorem restrictedWeight_sampleSet_eq_zero_iff {ℓ s : ℕ}
    (x : Fin ℓ → Bool) (draws : Fin s → Fin ℓ) :
    restrictedWeight x (sampleSet draws) = 0 ↔ drawHitCount x draws = 0 := by
  simp only [restrictedWeight, drawHitCount, sampleSet, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, mem_image, mem_univ, true_and]
  constructor
  · intro h r _
    exact h ⟨r, rfl⟩
  · rintro h _ ⟨r, rfl⟩
    exact h trivial

/-- Law of `fun r => x (draws r)` under uniform i.i.d. sampling with replacement is
`PMF.iid (bernPMF (|x| / ℓ)) s`. -/
private theorem map_uniform_draws_eq_iid_bern {ℓ s : ℕ} [Nonempty (Fin ℓ)] (x : Fin ℓ → Bool) :
    let p : ℝ := (hammingWeight x : ℝ) / (ℓ : ℝ)
    have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hp1 : p ≤ 1 := by
      have hℓ : 0 < ℓ := Fin.pos (Classical.arbitrary (Fin ℓ))
      rw [div_le_one (by exact_mod_cast hℓ)]
      exact_mod_cast hammingWeight_le x
    (PMF.uniformOfFintype (Fin s → Fin ℓ)).map (fun draws r => x (draws r)) =
      PMF.iid (bernPMF p hp0 hp1) s := by
  classical
  have hℓ : 0 < ℓ := Fin.pos (Classical.arbitrary (Fin ℓ))
  intro p hp0 hp1
  rw [← PMF.iid_uniformOfFintype (α := Fin ℓ) s, ← PMF.iid_map (PMF.uniformOfFintype (Fin ℓ)) x s]
  congr 1
  ext b
  rw [PMF.map_apply, tsum_fintype]
  have hcard_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  cases b
  · rw [bernPMF_false]
    have hcnt : (Finset.univ.filter fun j : Fin ℓ => false = x j).card = ℓ - hammingWeight x := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin ℓ)))
        (fun j => x j = true)
      have heq : (Finset.univ.filter fun j : Fin ℓ => false = x j) =
          (Finset.univ.filter fun j : Fin ℓ => ¬ x j = true) := by
        ext j; cases x j <;> simp
      rw [heq]; rw [Finset.card_fin] at h; rw [hammingWeight]; omega
    have hcongr : (∑ b : Fin ℓ,
          @ite ℝ≥0∞ (false = x b) (Classical.propDecidable _)
            (PMF.uniformOfFintype (Fin ℓ) b) 0) =
        ∑ a : Fin ℓ, if false = x a then PMF.uniformOfFintype (Fin ℓ) a else 0 :=
      Finset.sum_congr rfl fun a _ => by by_cases h : false = x a <;> simp [h]
    rw [hcongr]
    calc ∑ a : Fin ℓ, (if false = x a then PMF.uniformOfFintype (Fin ℓ) a else 0)
        = ((Finset.univ.filter fun j : Fin ℓ => false = x j).card : ℝ≥0∞) * (ℓ : ℝ≥0∞)⁻¹ := by
          simp [PMF.uniformOfFintype_apply, Finset.sum_ite]
      _ = ENNReal.ofReal ((ℓ - hammingWeight x : ℕ) : ℝ) * ENNReal.ofReal ((ℓ : ℝ)⁻¹) := by
          rw [hcnt, ENNReal.ofReal_natCast, ENNReal.ofReal_inv_of_pos hcard_pos,
            ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal (1 - p) := by
          rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          rw [Nat.cast_sub (hammingWeight_le x), sub_mul, mul_inv_cancel₀ (ne_of_gt hcard_pos)]
          simp only [p, div_eq_mul_inv]
  · rw [bernPMF_true]
    have hcnt : (Finset.univ.filter fun j : Fin ℓ => true = x j).card = hammingWeight x := by
      rw [hammingWeight]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact eq_comm
    have hcongr : (∑ b : Fin ℓ,
          @ite ℝ≥0∞ (true = x b) (Classical.propDecidable _)
            (PMF.uniformOfFintype (Fin ℓ) b) 0) =
        ∑ a : Fin ℓ, if true = x a then PMF.uniformOfFintype (Fin ℓ) a else 0 :=
      Finset.sum_congr rfl fun a _ => by by_cases h : true = x a <;> simp [h]
    rw [hcongr]
    calc ∑ a : Fin ℓ, (if true = x a then PMF.uniformOfFintype (Fin ℓ) a else 0)
        = ((Finset.univ.filter fun j : Fin ℓ => true = x j).card : ℝ≥0∞) * (ℓ : ℝ≥0∞)⁻¹ := by
          simp [PMF.uniformOfFintype_apply, Finset.sum_ite]
      _ = ENNReal.ofReal (hammingWeight x : ℝ) * ENNReal.ofReal ((ℓ : ℝ)⁻¹) := by
          rw [hcnt, ENNReal.ofReal_natCast, ENNReal.ofReal_inv_of_pos hcard_pos,
            ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal p := by
          rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          simp only [p, div_eq_mul_inv]

/-- First bullet of Lemma 4 (`lem:sample`): only requires the lower bound on `s`. -/
private theorem lem_sample_part1 {k ℓ s : ℕ} [Nonempty (Fin ℓ)] (x : Fin k → Fin ℓ → Bool)
    {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hx : ∀ i : Fin k, t / 8 ≤ (hammingWeight (x i) : ℝ))
    (hs_lo : 8 * (ℓ : ℝ) * Real.log ((k : ℝ) / δ) / t ≤ (s : ℝ)) :
    ((PMF.uniformOfFintype (Fin s → Fin ℓ)).toOuterMeasure
      {draws | ∃ i : Fin k, restrictedWeight (x i) (sampleSet draws) = 0}).toReal ≤ δ := by
  have hℓ : 0 < ℓ := Fin.pos (Classical.arbitrary (Fin ℓ))
  by_cases hk : k = 0
  · subst hk; simp [hδ.le]
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  by_cases hkδ : (k : ℝ) ≤ δ
  · calc _ ≤ (1 : ℝ≥0∞).toReal :=
          ENNReal.toReal_mono ENNReal.one_ne_top
            (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
      _ = 1 := ENNReal.toReal_one
      _ ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      _ ≤ δ := hkδ
  push Not at hkδ
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hlog_pos : 0 < Real.log ((k : ℝ) / δ) := Real.log_pos (by rwa [one_lt_div hδ])
  have hsub : {draws : Fin s → Fin ℓ | ∃ i : Fin k,
      restrictedWeight (x i) (sampleSet draws) = 0} =
      ⋃ i : Fin k, {draws | restrictedWeight (x i) (sampleSet draws) = 0} := by
    ext d; simp
  rw [hsub]
  have hle1 : (PMF.uniformOfFintype (Fin s → Fin ℓ)).toOuterMeasure
      (⋃ i : Fin k, {draws | restrictedWeight (x i) (sampleSet draws) = 0}) ≤
      ∑ i : Fin k, (PMF.uniformOfFintype (Fin s → Fin ℓ)).toOuterMeasure
        {draws | restrictedWeight (x i) (sampleSet draws) = 0} := by
    simpa using MeasureTheory.measure_biUnion_finset_le
      (μ := (PMF.uniformOfFintype (Fin s → Fin ℓ)).toOuterMeasure) Finset.univ
      (fun i : Fin k => {draws : Fin s → Fin ℓ |
        restrictedWeight (x i) (sampleSet draws) = 0})
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      (PMF.uniformOfFintype (Fin s → Fin ℓ)).toOuterMeasure
        {draws | restrictedWeight (x i) (sampleSet draws) = 0} ≠ ⊤ :=
    fun _ _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
  have hle2 : ((PMF.uniformOfFintype (Fin s → Fin ℓ)).toOuterMeasure
      (⋃ i : Fin k, {draws | restrictedWeight (x i) (sampleSet draws) = 0})).toReal ≤
      ∑ i : Fin k, ((PMF.uniformOfFintype (Fin s → Fin ℓ)).toOuterMeasure
        {draws | restrictedWeight (x i) (sampleSet draws) = 0}).toReal := by
    rw [← ENNReal.toReal_sum hne]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hne) hle1
  have hterm : ∀ i : Fin k, ((PMF.uniformOfFintype (Fin s → Fin ℓ)).toOuterMeasure
      {draws | restrictedWeight (x i) (sampleSet draws) = 0}).toReal ≤ δ / (k : ℝ) := by
    intro i
    let p : ℝ := (hammingWeight (x i) : ℝ) / (ℓ : ℝ)
    have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hp1 : p ≤ 1 := by rw [div_le_one hℓpos]; exact_mod_cast hammingWeight_le (x i)
    have heqset : {draws : Fin s → Fin ℓ | restrictedWeight (x i) (sampleSet draws) = 0} =
        (fun draws r => x i (draws r)) ⁻¹' {v : Fin s → Bool | hammingWeight v = 0} := by
      ext draws
      simp only [Set.mem_preimage]
      exact restrictedWeight_sampleSet_eq_zero_iff (x i) draws
    rw [heqset, ← PMF.toOuterMeasure_map_apply, map_uniform_draws_eq_iid_bern (x i)]
    have hzero : ((PMF.iid (bernPMF p hp0 hp1) s).toOuterMeasure
        {v : Fin s → Bool | hammingWeight v = 0}).toReal = (1 - p) ^ s := by
      have hsing : {v : Fin s → Bool | hammingWeight v = 0} = {fun _ => false} := by
        ext v; simp [hammingWeight_eq_zero_iff, funext_iff]
      rw [hsing, PMF.toOuterMeasure_apply_singleton, PMF.iid_apply]
      simp [bernPMF_false, ← ENNReal.ofReal_pow (sub_nonneg.mpr hp1),
        ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hp1) s)]
    rw [hzero]
    have h1mp : 1 - p ≤ Real.exp (-p) := by have := Real.add_one_le_exp (-p); linarith
    have hps : Real.log ((k : ℝ) / δ) ≤ p * (s : ℝ) := by
      have hplb : t / (8 * (ℓ : ℝ)) ≤ p := by
        change t / (8 * (ℓ : ℝ)) ≤ (hammingWeight (x i) : ℝ) / (ℓ : ℝ)
        rw [div_le_div_iff₀ (by positivity) hℓpos]
        nlinarith [hx i, hℓpos]
      calc Real.log ((k : ℝ) / δ)
          = (t / (8 * (ℓ : ℝ))) * (8 * (ℓ : ℝ) * Real.log ((k : ℝ) / δ) / t) := by field_simp
        _ ≤ p * (s : ℝ) := mul_le_mul hplb hs_lo (by positivity) hp0
    calc (1 - p) ^ s ≤ (Real.exp (-p)) ^ s := pow_le_pow_left₀ (sub_nonneg.mpr hp1) h1mp s
      _ = Real.exp (-(p * (s : ℝ))) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-Real.log ((k : ℝ) / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = δ / (k : ℝ) := by rw [Real.exp_neg, Real.exp_log (div_pos hkpos hδ), inv_div]
  calc _ ≤ ∑ _i : Fin k, δ / (k : ℝ) := le_trans hle2 (Finset.sum_le_sum fun i _ => hterm i)
    _ = δ := by simp [mul_div_cancel₀ δ (ne_of_gt hkpos)]

/-- **Lemma 4 (`lem:sample`, `main.tex:463-469`, [LSZ21, Lemma 8])**:
Let $x^{(1)}, \ldots, x^{(k)} \in \{0, 1\}^\ell$ satisfy $t / 8 \le |x^{(i)}| \le 2 t$ for all $i$.
For any sample size $s$ with $8 \ell \ln(k / \delta) / t \le s \le 16 \ell \ln(k / \delta) / t$,
drawing $s$ elements of $[\ell]$ independently with replacement to form $R$ satisfies:
1. $\Pr_R[\exists i, |x^{(i)}(R)| = 0] \le \delta$,
2. $\Pr_R[\exists i, |x^{(i)}(R)| > 64 \ln(k / \delta)] \le \delta$. -/
theorem lem_sample {k ℓ s : ℕ} [Nonempty (Fin ℓ)] (x : Fin k → Fin ℓ → Bool)
    {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hx : ∀ i : Fin k, t / 8 ≤ (hammingWeight (x i) : ℝ) ∧ (hammingWeight (x i) : ℝ) ≤ 2 * t)
    (hs_lo : 8 * (ℓ : ℝ) * Real.log ((k : ℝ) / δ) / t ≤ (s : ℝ))
    (hs_hi : (s : ℝ) ≤ 16 * (ℓ : ℝ) * Real.log ((k : ℝ) / δ) / t) :
    ((PMF.uniformOfFintype (Fin s → Fin ℓ)).toOuterMeasure
      {draws | ∃ i : Fin k, restrictedWeight (x i) (sampleSet draws) = 0}).toReal ≤ δ ∧
    ((PMF.uniformOfFintype (Fin s → Fin ℓ)).toOuterMeasure
      {draws | ∃ i : Fin k,
        64 * Real.log ((k : ℝ) / δ) < (restrictedWeight (x i) (sampleSet draws) : ℝ)}).toReal ≤
      δ := by
  refine ⟨lem_sample_part1 x ht hδ (fun i => (hx i).1) hs_lo, ?_⟩
  have hℓ : 0 < ℓ := Fin.pos (Classical.arbitrary (Fin ℓ))
  by_cases hk : k = 0
  · subst hk; simp [hδ.le]
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  by_cases hkδ : (k : ℝ) ≤ δ
  · calc _ ≤ (1 : ℝ≥0∞).toReal :=
          ENNReal.toReal_mono ENNReal.one_ne_top
            (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
      _ = 1 := ENNReal.toReal_one
      _ ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      _ ≤ δ := hkδ
  push Not at hkδ
  have hlog_pos : 0 < Real.log ((k : ℝ) / δ) := Real.log_pos (by rwa [one_lt_div hδ])
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hsubU : {draws : Fin s → Fin ℓ | ∃ i : Fin k,
      64 * Real.log ((k : ℝ) / δ) < (restrictedWeight (x i) (sampleSet draws) : ℝ)} =
      ⋃ i : Fin k, {draws |
        64 * Real.log ((k : ℝ) / δ) < (restrictedWeight (x i) (sampleSet draws) : ℝ)} := by
    ext d; simp
  rw [hsubU]
  have hle1 : (PMF.uniformOfFintype (Fin s → Fin ℓ)).toOuterMeasure
      (⋃ i : Fin k, {draws |
        64 * Real.log ((k : ℝ) / δ) < (restrictedWeight (x i) (sampleSet draws) : ℝ)}) ≤
      ∑ i : Fin k, (PMF.uniformOfFintype (Fin s → Fin ℓ)).toOuterMeasure
        {draws | 64 * Real.log ((k : ℝ) / δ) < (restrictedWeight (x i) (sampleSet draws) : ℝ)} := by
    simpa using MeasureTheory.measure_biUnion_finset_le
      (μ := (PMF.uniformOfFintype (Fin s → Fin ℓ)).toOuterMeasure) Finset.univ
      (fun i : Fin k => {draws : Fin s → Fin ℓ |
        64 * Real.log ((k : ℝ) / δ) < (restrictedWeight (x i) (sampleSet draws) : ℝ)})
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      (PMF.uniformOfFintype (Fin s → Fin ℓ)).toOuterMeasure
        {draws | 64 * Real.log ((k : ℝ) / δ) <
          (restrictedWeight (x i) (sampleSet draws) : ℝ)} ≠ ⊤ :=
    fun _ _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
  have hle2 : ((PMF.uniformOfFintype (Fin s → Fin ℓ)).toOuterMeasure
      (⋃ i : Fin k, {draws |
        64 * Real.log ((k : ℝ) / δ) < (restrictedWeight (x i) (sampleSet draws) : ℝ)})).toReal ≤
      ∑ i : Fin k, ((PMF.uniformOfFintype (Fin s → Fin ℓ)).toOuterMeasure
        {draws | 64 * Real.log ((k : ℝ) / δ) <
          (restrictedWeight (x i) (sampleSet draws) : ℝ)}).toReal := by
    rw [← ENNReal.toReal_sum hne]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hne) hle1
  have hterm : ∀ i : Fin k, ((PMF.uniformOfFintype (Fin s → Fin ℓ)).toOuterMeasure
      {draws | 64 * Real.log ((k : ℝ) / δ) <
        (restrictedWeight (x i) (sampleSet draws) : ℝ)}).toReal ≤ δ / (k : ℝ) := by
    intro i
    let p : ℝ := (hammingWeight (x i) : ℝ) / (ℓ : ℝ)
    have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hp1 : p ≤ 1 := by rw [div_le_one hℓpos]; exact_mod_cast hammingWeight_le (x i)
    have hsub : {draws : Fin s → Fin ℓ |
          64 * Real.log ((k : ℝ) / δ) < (restrictedWeight (x i) (sampleSet draws) : ℝ)} ⊆
        (fun draws r => x i (draws r)) ⁻¹'
          {v : Fin s → Bool | 64 * Real.log ((k : ℝ) / δ) ≤ (hammingWeight v : ℝ)} := by
      intro draws hd
      have hle : (restrictedWeight (x i) (sampleSet draws) : ℝ) ≤
          (drawHitCount (x i) draws : ℝ) := by
        exact_mod_cast restrictedWeight_sampleSet_le_drawHitCount (x i) draws
      exact le_trans (le_of_lt hd) hle
    have hmono : ((PMF.uniformOfFintype (Fin s → Fin ℓ)).toOuterMeasure
        {draws | 64 * Real.log ((k : ℝ) / δ) <
          (restrictedWeight (x i) (sampleSet draws) : ℝ)}).toReal ≤
        ((PMF.iid (bernPMF p hp0 hp1) s).toOuterMeasure
          {v : Fin s → Bool | 64 * Real.log ((k : ℝ) / δ) ≤ (hammingWeight v : ℝ)}).toReal := by
      rw [← map_uniform_draws_eq_iid_bern (x i), PMF.toOuterMeasure_map_apply]
      exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        ((PMF.uniformOfFintype (Fin s → Fin ℓ)).toOuterMeasure.mono hsub)
    have hchern := iid_bern_tail_le (m := s) hp0 hp1 (t := 2) (by norm_num)
      (64 * Real.log ((k : ℝ) / δ))
    have h1p : (1 - p + p * 2) ^ s ≤ Real.exp (p * (s : ℝ)) := by
      have he : 1 - p + p * 2 ≤ Real.exp p := by have := Real.add_one_le_exp p; linarith
      calc (1 - p + p * 2) ^ s ≤ (Real.exp p) ^ s := pow_le_pow_left₀ (by linarith) he s
        _ = Real.exp (p * (s : ℝ)) := by rw [← Real.exp_nat_mul, mul_comm]
    have hps_hi : p * (s : ℝ) ≤ 32 * Real.log ((k : ℝ) / δ) := by
      have hpub : p ≤ 2 * t / (ℓ : ℝ) := by
        change (hammingWeight (x i) : ℝ) / (ℓ : ℝ) ≤ 2 * t / (ℓ : ℝ)
        exact div_le_div_of_nonneg_right (hx i).2 (le_of_lt hℓpos)
      calc p * (s : ℝ) ≤ (2 * t / (ℓ : ℝ)) * (16 * (ℓ : ℝ) * Real.log ((k : ℝ) / δ) / t) :=
            mul_le_mul hpub hs_hi (Nat.cast_nonneg s) (by positivity)
        _ = 32 * Real.log ((k : ℝ) / δ) := by field_simp; ring
    have h2pow : (2 : ℝ) ^ (-(64 * Real.log ((k : ℝ) / δ))) =
        Real.exp (-(64 * Real.log 2) * Real.log ((k : ℝ) / δ)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
    have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hexp_le : -(64 * Real.log 2) * Real.log ((k : ℝ) / δ) + p * (s : ℝ) ≤
        -Real.log ((k : ℝ) / δ) := by nlinarith
    calc _ ≤ (2 : ℝ) ^ (-(64 * Real.log ((k : ℝ) / δ))) * (1 - p + p * 2) ^ s :=
          le_trans hmono hchern
      _ ≤ Real.exp (-(64 * Real.log 2) * Real.log ((k : ℝ) / δ)) * Real.exp (p * (s : ℝ)) := by
          rw [h2pow]; exact mul_le_mul_of_nonneg_left h1p (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-(64 * Real.log 2) * Real.log ((k : ℝ) / δ) + p * (s : ℝ)) := by
          rw [← Real.exp_add]
      _ ≤ Real.exp (-Real.log ((k : ℝ) / δ)) := Real.exp_le_exp.mpr hexp_le
      _ = δ / (k : ℝ) := by rw [Real.exp_neg, Real.exp_log (div_pos hkpos hδ), inv_div]
  calc _ ≤ ∑ _i : Fin k, δ / (k : ℝ) := le_trans hle2 (Finset.sum_le_sum fun i _ => hterm i)
    _ = δ := by simp [mul_div_cancel₀ δ (ne_of_gt hkpos)]

/-- Ceiling-instantiated version of Lemma 4 (`lem:sample`) for
$s = \lceil 8 \ell \ln(k / \delta) / t \rceil$ when $0 < \delta \le k / 2$. -/
theorem lem_sample_ceil {k ℓ : ℕ} [Nonempty (Fin ℓ)] (x : Fin k → Fin ℓ → Bool)
    {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hδk : δ ≤ (k : ℝ) / 2)
    (hx : ∀ i : Fin k, t / 8 ≤ (hammingWeight (x i) : ℝ) ∧ (hammingWeight (x i) : ℝ) ≤ 2 * t) :
    let s : ℕ := Nat.ceil (8 * (ℓ : ℝ) * Real.log ((k : ℝ) / δ) / t)
    ((PMF.uniformOfFintype (Fin s → Fin ℓ)).toOuterMeasure
      {draws | ∃ i : Fin k, restrictedWeight (x i) (sampleSet draws) = 0}).toReal ≤ δ ∧
    ((PMF.uniformOfFintype (Fin s → Fin ℓ)).toOuterMeasure
      {draws | ∃ i : Fin k,
        64 * Real.log ((k : ℝ) / δ) < (restrictedWeight (x i) (sampleSet draws) : ℝ)}).toReal ≤
      δ := by
  have hℓ : 0 < ℓ := Fin.pos (Classical.arbitrary (Fin ℓ))
  set u : ℝ := 8 * (ℓ : ℝ) * Real.log ((k : ℝ) / δ) / t
  set s : ℕ := Nat.ceil u
  have h2le : (2 : ℝ) ≤ (k : ℝ) / δ := by rw [le_div_iff₀ hδ]; linarith
  have hlog2 : (69 / 100 : ℝ) < Real.log ((k : ℝ) / δ) :=
    lt_of_lt_of_le (by have := Real.log_two_gt_d9; linarith) (Real.log_le_log (by norm_num) h2le)
  have hu_pos : 0 < u := by
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
    positivity
  have hs_lo : u ≤ (s : ℝ) := Nat.le_ceil u
  by_cases hu1 : 1 ≤ u
  · have hs_hi : (s : ℝ) ≤ 16 * (ℓ : ℝ) * Real.log ((k : ℝ) / δ) / t := by
      have hlt := Nat.ceil_lt_add_one (le_of_lt hu_pos)
      have h2u : 2 * u = 16 * (ℓ : ℝ) * Real.log ((k : ℝ) / δ) / t := by simp only [u]; ring
      linarith
    exact lem_sample x ht hδ hx hs_lo hs_hi
  · push Not at hu1
    have hs1 : s = 1 := by
      have hle : s ≤ 1 := Nat.ceil_le.mpr (by exact_mod_cast le_of_lt hu1)
      have hge : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have : u ≤ 0 := by rw [h0] at hs_lo; simpa using hs_lo
        linarith)
      omega
    refine ⟨lem_sample_part1 x ht hδ (fun i => (hx i).1) hs_lo, ?_⟩
    have hempty : {draws : Fin s → Fin ℓ | ∃ i : Fin k,
        64 * Real.log ((k : ℝ) / δ) < (restrictedWeight (x i) (sampleSet draws) : ℝ)} = ∅ := by
      ext draws
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨i, hi⟩
      have hle1 : restrictedWeight (x i) (sampleSet draws) ≤ 1 := by
        calc restrictedWeight (x i) (sampleSet draws)
            ≤ drawHitCount (x i) draws := restrictedWeight_sampleSet_le_drawHitCount _ _
          _ ≤ s := by
              calc drawHitCount (x i) draws ≤ (Finset.univ : Finset (Fin s)).card :=
                    Finset.card_le_univ _
                _ = s := Finset.card_fin s
          _ = 1 := hs1
      have hle1r : (restrictedWeight (x i) (sampleSet draws) : ℝ) ≤ 1 := by exact_mod_cast hle1
      linarith
    rw [hempty]; simp [hδ.le]

/-! ### Theorem 7 (`thm:cgt`, [BDKS17, Theorem 2]) -/

/-- Boolean matrix-vector product $[x^T R]_{>0} \in \{0, 1\}^k$ for $x \in \{0, 1\}^n$ and
$R \in \{0, 1\}^{n \times k}$. -/
def cgtOutcome {n k : ℕ} (R : Matrix (Fin n) (Fin k) Bool) (x : Fin n → Bool) : Fin k → Bool :=
  fun t => decide (∃ i : Fin n, x i = true ∧ R i t = true)

theorem cgtOutcome_apply {n k : ℕ} (R : Matrix (Fin n) (Fin k) Bool)
    (x : Fin n → Bool) (t : Fin k) :
    cgtOutcome R x t = decide (∃ i : Fin n, x i = true ∧ R i t = true) := by
  rfl

/-- COMP decoder recovering $\hat{x} \in \{0, 1\}^n$ from $R$ and $y = [x^T R]_{>0}$. -/
def compDecode {n k : ℕ} (R : Matrix (Fin n) (Fin k) Bool) (y : Fin k → Bool) : Fin n → Bool :=
  fun i => decide (∀ t : Fin k, R i t = true → y t = true)

theorem compDecode_eq_true_of_true {n k : ℕ} (R : Matrix (Fin n) (Fin k) Bool)
    (x : Fin n → Bool) {i : Fin n} (hi : x i = true) :
    compDecode R (cgtOutcome R x) i = true := by
  simp only [compDecode, decide_eq_true_eq]
  intro t hRit
  simp only [cgtOutcome, decide_eq_true_eq]
  exact ⟨i, hi, hRit⟩

/-- Number of tests $k(n, d, \delta) = \lceil 4 d (\ln(\max(n, 1)) + \ln(1 / \delta)) \rceil$. -/
noncomputable def cgtTests (n d : ℕ) (δ : ℝ) : ℕ :=
  Nat.ceil (4 * (d : ℝ) * (Real.log (max n 1 : ℕ) + Real.log (1 / δ)))

/-- Distribution $\mathcal{D}$ over $n \times k$ Boolean matrices with i.i.d. Bernoulli($1/(2d)$)
entries for Theorem 7 (`thm:cgt`). -/
noncomputable def cgtMatrixDist (n k d : ℕ) (hd : 0 < d) : PMF (Matrix (Fin n) (Fin k) Bool) :=
  let p : ℝ := (2 * (d : ℝ))⁻¹
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  (PMF.iid (PMF.iid (bernPMF p hp0 hp1) n) k).map fun cols => Matrix.of fun i t => cols t i

/-- **Theorem 7 (`thm:cgt`, `main.tex:490-495`, [BDKS17, Theorem 2])**:
For positive integers $d \le n$ and $0 < \delta < 1$, the distribution `cgtMatrixDist n k d hd`
over $n \times k$ Boolean matrices with $k = \lceil 4 d (\ln n + \ln(1/\delta)) \rceil =
O(d(\log n + \log(1/\delta)))$ satisfies: for every $x \in \{0, 1\}^n$ with $|x| \le d$,
`compDecode R (cgtOutcome R x) = x` with probability at least $1 - \delta$. -/
theorem thm_cgt {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let k := cgtTests n d δ
    ((k : ℝ) ≤ 4 * (d : ℝ) * (Real.log (n : ℝ) + Real.log (1 / δ)) + 1) ∧
    ∀ x : Fin n → Bool, hammingWeight x ≤ d →
      ((cgtMatrixDist n k d hd).toOuterMeasure
        {R | compDecode R (cgtOutcome R x) ≠ x}).toReal ≤ δ := by
  classical
  set k := cgtTests n d δ
  have hn1 : 1 ≤ n := le_trans hd hdn
  have hmax : (max n 1 : ℕ) = n := max_eq_left hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hlogδ : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg (by rw [one_le_div hδ0]; exact le_of_lt hδ1)
  constructor
  · have hlt := Nat.ceil_lt_add_one
      (show 0 ≤ 4 * (d : ℝ) * (Real.log (max n 1 : ℕ) + Real.log (1 / δ)) by
        rw [hmax]; positivity)
    simp only [k, cgtTests, hmax] at hlt ⊢
    linarith
  · intro x hxd
    let p : ℝ := (2 * (d : ℝ))⁻¹
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    let μ := PMF.iid (PMF.iid (bernPMF p hp0 hp1) n) k
    rw [cgtMatrixDist, PMF.toOuterMeasure_map_apply]
    have hsub : (fun cols => Matrix.of fun (i : Fin n) (t : Fin k) => cols t i) ⁻¹'
          {R | compDecode R (cgtOutcome R x) ≠ x} ⊆
        ⋃ i : Fin n, {cols : Fin k → Fin n → Bool |
          x i = false ∧ ∀ t : Fin k, cols t i = true →
            ∃ j : Fin n, x j = true ∧ cols t j = true} := by
      intro cols hcols
      simp only [Set.mem_preimage, ne_eq, funext_iff, not_forall] at hcols
      obtain ⟨i, hi⟩ := hcols
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      cases hxi : x i
      · refine ⟨rfl, ?_⟩
        have htrue : compDecode (Matrix.of fun a b => cols b a)
            (cgtOutcome (Matrix.of fun a b => cols b a) x) i = true := by
          rw [hxi] at hi
          exact Bool.eq_true_of_not_eq_false hi
        simp only [compDecode, cgtOutcome, Matrix.of_apply] at htrue
        intro t hti
        exact of_decide_eq_true (of_decide_eq_true htrue t hti)
      · exfalso
        exact hi (compDecode_eq_true_of_true (Matrix.of fun a b => cols b a) x hxi |>.trans
          hxi.symm)
    have hle_union : (μ.toOuterMeasure
        ((fun cols => Matrix.of fun i t => cols t i) ⁻¹'
          {R | compDecode R (cgtOutcome R x) ≠ x})).toReal ≤
        ∑ i : Fin n, (μ.toOuterMeasure {cols | x i = false ∧
          ∀ t : Fin k, cols t i = true → ∃ j : Fin n, x j = true ∧ cols t j = true}).toReal := by
      have h1 := μ.toOuterMeasure.mono hsub
      have h2 : μ.toOuterMeasure (⋃ i : Fin n, {cols | x i = false ∧
            ∀ t : Fin k, cols t i = true → ∃ j : Fin n, x j = true ∧ cols t j = true}) ≤
          ∑ i : Fin n, μ.toOuterMeasure {cols | x i = false ∧
            ∀ t : Fin k, cols t i = true → ∃ j : Fin n, x j = true ∧ cols t j = true} := by
        simpa using MeasureTheory.measure_biUnion_finset_le (μ := μ.toOuterMeasure) Finset.univ
          (fun i : Fin n => {cols : Fin k → Fin n → Bool | x i = false ∧
            ∀ t : Fin k, cols t i = true → ∃ j : Fin n, x j = true ∧ cols t j = true})
      have hne : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          μ.toOuterMeasure {cols | x i = false ∧
            ∀ t : Fin k, cols t i = true → ∃ j : Fin n, x j = true ∧ cols t j = true} ≠ ⊤ :=
        fun _ _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
      rw [← ENNReal.toReal_sum hne]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hne) (le_trans h1 h2)
    have hterm : ∀ i : Fin n,
        (μ.toOuterMeasure {cols | x i = false ∧
          ∀ t : Fin k, cols t i = true → ∃ j : Fin n, x j = true ∧ cols t j = true}).toReal ≤
        δ / (n : ℝ) := by
      intro i
      by_cases hxi : x i = false
      · let sep (c : Fin n → Bool) : Bool :=
          decide (c i = true ∧ ∀ j : Fin n, x j = true → c j = false)
        have hsep : ((PMF.iid (bernPMF p hp0 hp1) n).map sep) true =
            ENNReal.ofReal (p * (1 - p) ^ hammingWeight x) := by
          rw [PMF.map_apply, tsum_fintype]
          have hsum : (∑ c : Fin n → Bool,
                if true = sep c then PMF.iid (bernPMF p hp0 hp1) n c else 0) =
              ∏ j : Fin n,
                if j = i then ENNReal.ofReal p
                else if x j = true then ENNReal.ofReal (1 - p) else 1 := by
            have hpt : ∀ c : Fin n → Bool,
                (if true = sep c then PMF.iid (bernPMF p hp0 hp1) n c else 0) =
                  ∏ j : Fin n,
                    if j = i then (if c j = true then ENNReal.ofReal p else 0)
                    else if x j = true then (if c j = false then ENNReal.ofReal (1 - p) else 0)
                    else bernPMF p hp0 hp1 (c j) := by
              intro c
              rw [PMF.iid_apply]
              by_cases hc : sep c = true
              · have hce : true = sep c := hc.symm
                simp only [ite_eq_left hce]
                have hspec : c i = true ∧ ∀ j : Fin n, x j = true → c j = false := by
                  simpa [sep] using hc
                refine Finset.prod_congr rfl fun j _ => ?_
                by_cases hji : j = i
                · subst hji; simp only [↓reduceIte, hspec.1, bernPMF_true]
                · by_cases hxj : x j = true
                  · simp only [hji, hxj, ↓reduceIte, hspec.2 j hxj, bernPMF_false]
                  · simp only [hji, hxj, ↓reduceIte, Bool.false_eq_true]
              · have hce : ¬ (true = sep c) := fun h => hc h.symm
                simp only [ite_eq_right hce]
                have hfail : ¬ (c i = true ∧ ∀ j : Fin n, x j = true → c j = false) := by
                  simpa [sep] using hc
                symm
                by_cases hci : c i = true
                · have hex : ∃ j : Fin n, x j = true ∧ c j ≠ false := by
                    by_contra hall
                    push Not at hall
                    exact hfail ⟨hci, hall⟩
                  obtain ⟨j, hxj, hcj⟩ := hex
                  have hji : j ≠ i := fun heq => by
                    subst heq; rw [hxi] at hxj; exact Bool.noConfusion hxj
                  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hji, hxj, hcj])
                · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hci])
            simp_rw [hpt]
            rw [← Fintype.prod_sum
              (fun (j : Fin n) (b : Bool) =>
                if j = i then (if b = true then ENNReal.ofReal p else 0)
                else if x j = true then (if b = false then ENNReal.ofReal (1 - p) else 0)
                else bernPMF p hp0 hp1 b)]
            refine Finset.prod_congr rfl fun j _ => ?_
            split_ifs with hji hxj
            · simp
            · simp
            · simp only [Fintype.sum_bool, bernPMF_true, bernPMF_false]
              rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]
          have hcongr : (∑ b : Fin n → Bool,
                @ite ℝ≥0∞ (true = sep b) (Classical.propDecidable _)
                  (PMF.iid (bernPMF p hp0 hp1) n b) 0) =
              ∑ c : Fin n → Bool,
                if true = sep c then PMF.iid (bernPMF p hp0 hp1) n c else 0 := by
            refine Finset.sum_congr rfl fun c _ => ?_
            by_cases hc : true = sep c <;> simp [hc]
          rw [hcongr, hsum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [↓reduceIte]
          have herase : (∏ j ∈ Finset.univ.erase i,
                if j = i then ENNReal.ofReal p
                else if x j = true then ENNReal.ofReal (1 - p) else 1) =
              ENNReal.ofReal ((1 - p) ^ hammingWeight x) := by
            have h1 : ∀ j ∈ Finset.univ.erase i,
                (if j = i then ENNReal.ofReal p
                  else if x j = true then ENNReal.ofReal (1 - p) else 1) =
                (if x j = true then ENNReal.ofReal (1 - p) else 1) := by
              intro j hj; simp [(Finset.mem_erase.mp hj).1]
            rw [Finset.prod_congr rfl h1]
            have h2 : (Finset.univ.erase i).filter (fun j : Fin n => x j = true) =
                Finset.univ.filter (fun j : Fin n => x j = true) := by
              ext j; simp only [mem_filter, mem_erase, mem_univ, and_true, true_and,
                and_iff_right_iff_imp]
              intro hxj heq; subst heq; rw [hxi] at hxj; exact Bool.noConfusion hxj
            simp only [Finset.prod_ite, Finset.prod_const, one_pow, mul_one, h2,
              ← ENNReal.ofReal_pow (sub_nonneg.mpr hp1)]
            rfl
          rw [herase, ← ENNReal.ofReal_mul hp0]
        let qsep : ℝ := p * (1 - p) ^ hammingWeight x
        have hqsep0 : 0 ≤ qsep := mul_nonneg hp0 (pow_nonneg (sub_nonneg.mpr hp1) _)
        have hqsep1 : qsep ≤ 1 := by
          calc qsep ≤ 1 * 1 := mul_le_mul hp1 (pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith))
                (pow_nonneg (sub_nonneg.mpr hp1) _) zero_le_one
            _ = 1 := one_mul 1
        have hmap_sep : μ.map (fun cols t => sep (cols t)) =
            PMF.iid (bernPMF qsep hqsep0 hqsep1) k := by
          rw [← PMF.iid_map (PMF.iid (bernPMF p hp0 hp1) n) sep k]
          congr 1
          ext b
          cases b
          · rw [bernPMF_false]
            have htot := PMF.tsum_coe ((PMF.iid (bernPMF p hp0 hp1) n).map sep)
            rw [tsum_fintype, Fintype.sum_bool, hsep] at htot
            have hsub2 : ENNReal.ofReal (1 - qsep) = 1 - ENNReal.ofReal qsep := by
              rw [ENNReal.ofReal_sub _ hqsep0, ENNReal.ofReal_one]
            rw [hsub2]
            exact Eq.symm (ENNReal.sub_eq_of_eq_add ENNReal.ofReal_ne_top
              (by rw [add_comm]; exact htot.symm))
          · exact hsep
        have hsub_i : {cols : Fin k → Fin n → Bool | x i = false ∧
              ∀ t : Fin k, cols t i = true → ∃ j : Fin n, x j = true ∧ cols t j = true} ⊆
            (fun cols t => sep (cols t)) ⁻¹' {fun _ => false} := by
          intro cols hcols
          simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
          intro t
          simp only [sep, decide_eq_false_iff_not, not_and, not_forall]
          intro hcti
          obtain ⟨j, hxj, hctj⟩ := hcols.2 t hcti
          exact ⟨j, hxj, by simp [hctj]⟩
        have hmono_i : (μ.toOuterMeasure {cols | x i = false ∧
              ∀ t : Fin k, cols t i = true → ∃ j : Fin n, x j = true ∧ cols t j = true}).toReal ≤
            (1 - qsep) ^ k := by
          have h1 := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (μ.toOuterMeasure.mono hsub_i)
          rw [← PMF.toOuterMeasure_map_apply, hmap_sep, PMF.toOuterMeasure_apply_singleton,
            PMF.iid_apply] at h1
          simpa [bernPMF_false, ← ENNReal.ofReal_pow (sub_nonneg.mpr hqsep1),
            ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hqsep1) k)] using h1
        have hqsep_lb : (4 * (d : ℝ))⁻¹ ≤ qsep := by
          have hbern : (1 / 2 : ℝ) ≤ (1 - p) ^ hammingWeight x := by
            have h1 := one_add_mul_le_pow (a := -p) (by linarith) (hammingWeight x)
            have hsubp : 1 + -p = 1 - p := by ring
            rw [hsubp] at h1
            have hxd_r : (hammingWeight x : ℝ) ≤ (d : ℝ) := by exact_mod_cast hxd
            have hdp : (hammingWeight x : ℝ) * p ≤ 1 / 2 := by
              change (hammingWeight x : ℝ) * (2 * (d : ℝ))⁻¹ ≤ 1 / 2
              rw [mul_inv_le_iff₀ (by positivity)]; linarith
            linarith
          calc (4 * (d : ℝ))⁻¹ = p * (1 / 2 : ℝ) := by simp only [p]; field_simp; ring
            _ ≤ p * (1 - p) ^ hammingWeight x := mul_le_mul_of_nonneg_left hbern hp0
        have h1mq : 1 - qsep ≤ Real.exp (-(4 * (d : ℝ))⁻¹) := by
          have := Real.add_one_le_exp (-qsep)
          exact le_trans (by linarith) (Real.exp_le_exp.mpr (by linarith))
        have hk_lb : 4 * (d : ℝ) * (Real.log (n : ℝ) + Real.log (1 / δ)) ≤ (k : ℝ) := by
          have := Nat.le_ceil (4 * (d : ℝ) * (Real.log (max n 1 : ℕ) + Real.log (1 / δ)))
          simpa only [k, cgtTests, hmax] using this
        have hexp_le : (k : ℝ) * -(4 * (d : ℝ))⁻¹ ≤ -(Real.log (n : ℝ) + Real.log (1 / δ)) := by
          have hpos4d : (0 : ℝ) < 4 * (d : ℝ) := by positivity
          have : (Real.log (n : ℝ) + Real.log (1 / δ)) ≤ (k : ℝ) * (4 * (d : ℝ))⁻¹ := by
            rw [le_mul_inv_iff₀ hpos4d]; linarith
          linarith
        calc _ ≤ (1 - qsep) ^ k := hmono_i
          _ ≤ (Real.exp (-(4 * (d : ℝ))⁻¹)) ^ k :=
              pow_le_pow_left₀ (sub_nonneg.mpr hqsep1) h1mq k
          _ = Real.exp ((k : ℝ) * -(4 * (d : ℝ))⁻¹) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (-(Real.log (n : ℝ) + Real.log (1 / δ))) := Real.exp_le_exp.mpr hexp_le
          _ = δ / (n : ℝ) := by
              rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
                Real.exp_log hnpos, Real.exp_log (div_pos one_pos hδ0), one_div, inv_inv]
              ring
      · have hempty : {cols : Fin k → Fin n → Bool | x i = false ∧
            ∀ t : Fin k, cols t i = true → ∃ j : Fin n, x j = true ∧ cols t j = true} = ∅ := by
          ext cols; simp [hxi]
        rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]; positivity
    calc _ ≤ ∑ _i : Fin n, δ / (n : ℝ) :=
          le_trans hle_union (Finset.sum_le_sum fun i _ => hterm i)
      _ = δ := by simp [mul_div_cancel₀ δ (ne_of_gt hnpos)]

end Papers.arxiv_2109_02115
