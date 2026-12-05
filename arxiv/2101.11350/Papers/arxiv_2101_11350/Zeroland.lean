module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabien Le Floc'h, "Entropy of
   Mersenne-Twisters", arXiv:2101.11350, https://arxiv.org/abs/2101.11350. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2101_11350.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Zeroland Hamming-Weight Moving Average and Null-Hypothesis Moments

This module formalizes Section 4 (*"Reaching and escaping zeroland"*) of Fabien Le Floc'h,
*"Entropy of Mersenne-Twisters"* (`arXiv:2101.11350`), including Equation (4) (`main.tex:261-263`)
and the null-hypothesis moment claims (`main.tex:264`).

## Main results

- `Papers.arxiv_2101_11350.hammingNorm_zmod2_eq_sum`: the Hamming weight of a binary word in
  $\mathbb{F}_2^w$ equals the sum of its $\{0, 1\}$ bit indicators.
- `Papers.arxiv_2101_11350.hammingMovingAverage_nonneg` and `hammingMovingAverage_le_one`:
  deterministic bounds $0 \le \gamma_{n,p} \le 1$.
- `Papers.arxiv_2101_11350.integral_hammingMovingAverage_eq_half`: under the null hypothesis
  of fair binary bits ($\mathbb{P}(Y_{i,j,b} = 1) = 1/2$), $\mathbb{E}[\gamma_{n,p}] = 1/2$
  (Section 4, `main.tex:264`).
- `Papers.arxiv_2101_11350.variance_hammingMovingAverage_eq`: when the $pkw$ output bits in
  the window are pairwise independent and fair, $\mathrm{Var}(\gamma_{n,p}) = 1/(4pkw)$
  (Section 4, `main.tex:264`).
- `Papers.arxiv_2101_11350.chebyshev_hammingMovingAverage`: Chebyshev concentration bound for
  $\gamma_{n,p}$ around $1/2$.
- `Papers.arxiv_2101_11350.integral_hammingMovingAverage_uniform_eq_half` and
  `variance_hammingMovingAverage_uniform_eq`: unconditional intended-domain instantiation on the
  canonical i.i.d. fair-bit product space $(\mathrm{Fin}\,p \times \mathrm{Fin}\,k \times
  \mathrm{Fin}\,w \to \mathrm{Bool})$ proving joint non-vacuity of the null-hypothesis
  assumptions.
-/

public section

namespace Papers.arxiv_2101_11350

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

/-! ### Deterministic properties of Hamming weight and $\gamma_{n,p}$ -/

/-- Real indicator of a single $\mathbb{F}_2$ bit taking value `1`. -/
def bitIndicator {Ω : Type*} (X : Ω → ZMod 2) (ω : Ω) : ℝ :=
  if X ω = 1 then 1 else 0

/-- The Hamming weight of a binary vector $v \in \mathbb{F}_2^w$ equals the sum of its bit
indicators. -/
theorem hammingNorm_zmod2_eq_sum {w : ℕ} (v : Fin w → ZMod 2) :
    (hammingNorm v : ℝ) = ∑ b : Fin w, (if v b = 1 then (1 : ℝ) else 0) := by
  have hne_iff : ∀ x : ZMod 2, x ≠ 0 ↔ x = 1 := by
    rintro ⟨v, hv⟩
    interval_cases v
    · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd (congrArg Fin.val h) Nat.zero_ne_one⟩
    · exact ⟨fun _ ↦ rfl, fun _ h ↦ absurd (congrArg Fin.val h) Nat.one_ne_zero⟩
  have hcard : hammingNorm v = (Finset.univ.filter (fun b : Fin w ↦ v b = 1)).card := by
    simp only [hammingNorm, hne_iff]
  rw [hcard, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp

/-- The Hamming-weight moving average $\gamma_{n,p}$ is always nonnegative. -/
theorem hammingMovingAverage_nonneg {k w : ℕ}
    (y : ℕ → Fin k → (Fin w → ZMod 2)) (n p : ℕ) :
    0 ≤ hammingMovingAverage y n p := by
  rw [hammingMovingAverage_eq]
  apply div_nonneg
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  · positivity

/-- The Hamming-weight moving average $\gamma_{n,p}$ is at most $1$ whenever $p, k, w > 0$. -/
theorem hammingMovingAverage_le_one {k w : ℕ} (hk : 0 < k) (hw : 0 < w)
    (y : ℕ → Fin k → (Fin w → ZMod 2)) (n : ℕ) {p : ℕ} (hp : 0 < p) :
    hammingMovingAverage y n p ≤ 1 := by
  rw [hammingMovingAverage_eq]
  have hden : (0 : ℝ) < (p : ℝ) * (k : ℝ) * (w : ℝ) := by positivity
  rw [div_le_one hden]
  have hbound : ∑ i ∈ Finset.Ico n (n + p), ∑ j : Fin k, (hammingNorm (y i j) : ℝ) ≤
      ∑ _i ∈ Finset.Ico n (n + p), ∑ _j : Fin k, (w : ℝ) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hle : hammingNorm (y i j) ≤ w := by
      simpa using hammingNorm_le_card_fintype (x := y i j)
    exact_mod_cast hle
  calc ∑ i ∈ Finset.Ico n (n + p), ∑ j : Fin k, (hammingNorm (y i j) : ℝ)
      ≤ ∑ _i ∈ Finset.Ico n (n + p), ∑ _j : Fin k, (w : ℝ) := hbound
    _ = (p : ℝ) * (k : ℝ) * (w : ℝ) := by
        simp [Nat.card_Ico, mul_assoc]

/-! ### Fair-bit mean and variance -/

private lemma bitIndicator_eq_indicator {Ω : Type*} (X : Ω → ZMod 2) :
    bitIndicator X = Set.indicator {ω | X ω = 1} (fun _ ↦ (1 : ℝ)) := by
  ext ω
  simp [bitIndicator, Set.indicator]

private lemma memLp_bitIndicator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ZMod 2} (hm : MeasurableSet {ω | X ω = 1}) :
    MemLp (bitIndicator X) 2 μ := by
  have hmeas : AEStronglyMeasurable (bitIndicator X) μ := by
    rw [bitIndicator_eq_indicator]
    exact (measurable_const.indicator hm).aestronglyMeasurable
  refine MemLp.of_bound hmeas 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [bitIndicator]
  split_ifs <;> norm_num

private lemma integral_bitIndicator_eq_half {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ZMod 2} (hm : MeasurableSet {ω | X ω = 1})
    (hp : μ {ω | X ω = 1} = (1 : ℝ≥0∞) / 2) :
    ∫ ω, bitIndicator X ω ∂μ = 1 / 2 := by
  rw [bitIndicator_eq_indicator, MeasureTheory.integral_indicator_const _ hm, smul_eq_mul, mul_one,
    Measure.real, hp]
  norm_num

private lemma variance_bitIndicator_eq_quarter {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ZMod 2} (hm : MeasurableSet {ω | X ω = 1})
    (hp : μ {ω | X ω = 1} = (1 : ℝ≥0∞) / 2) :
    ProbabilityTheory.variance (bitIndicator X) μ = 1 / 4 := by
  have hLp := memLp_bitIndicator (μ := μ) hm
  rw [ProbabilityTheory.variance_eq_sub hLp]
  have hsq : (bitIndicator X) ^ 2 = bitIndicator X := by
    ext ω
    simp only [Pi.pow_apply, bitIndicator]
    split_ifs <;> norm_num
  rw [hsq, integral_bitIndicator_eq_half hm hp]
  norm_num

private lemma integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := integrable_finset_sum_real s f hfs
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add hfa hsum_int, ih hfs]

private lemma memLp_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (∑ i ∈ s, f i) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Null-hypothesis moments of $\gamma_{n,p}$ (Section 4, `main.tex:264`) -/

private lemma hammingMovingAverage_eq_window_sum {k w : ℕ}
    (y : ℕ → Fin k → (Fin w → ZMod 2)) (n p : ℕ) :
    hammingMovingAverage y n p =
      ((p : ℝ) * (k : ℝ) * (w : ℝ))⁻¹ *
        ∑ t : Fin p × Fin k × Fin w,
          (if y (n + t.1.val) t.2.1 t.2.2 = 1 then (1 : ℝ) else 0) := by
  rw [hammingMovingAverage_eq, div_eq_inv_mul]
  congr 1
  have hIco : ∑ i ∈ Finset.Ico n (n + p), ∑ j : Fin k, (hammingNorm (y i j) : ℝ) =
      ∑ i : Fin p, ∑ j : Fin k, (hammingNorm (y (n + i.val) j) : ℝ) := by
    refine Finset.sum_bij (fun i hi ↦ (⟨i - n, by simp at hi; omega⟩ : Fin p)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ h
      simp at hi₁ hi₂
      have := congrArg Fin.val h
      dsimp at this
      omega
    · intro i _
      refine ⟨n + i.val, by simp [i.isLt], ?_⟩
      apply Fin.ext; dsimp; omega
    · intro i hi
      simp at hi
      have hadd : n + (i - n) = i := by omega
      simp [hadd]
  rw [hIco]
  simp_rw [hammingNorm_zmod2_eq_sum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]

/-- **Section 4 (`main.tex:264`)**: Under the null hypothesis that every output bit in the
moving-average window is fair ($\mathbb{P}(Y_{i,j,b} = 1) = 1/2$), the expectation of the
Hamming-weight moving average $\gamma_{n,p}$ is $1/2$. -/
theorem integral_hammingMovingAverage_eq_half {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k w n p : ℕ} (hp : 0 < p) (hk : 0 < k) (hw : 0 < w)
    (Y : Ω → ℕ → Fin k → (Fin w → ZMod 2))
    (hmeas : ∀ t : Fin p × Fin k × Fin w,
      MeasurableSet {ω | Y ω (n + t.1.val) t.2.1 t.2.2 = 1})
    (hfair : ∀ t : Fin p × Fin k × Fin w,
      μ {ω | Y ω (n + t.1.val) t.2.1 t.2.2 = 1} = (1 : ℝ≥0∞) / 2) :
    ∫ ω, hammingMovingAverage (Y ω) n p ∂μ = 1 / 2 := by
  let Z : Fin p × Fin k × Fin w → Ω → ℝ :=
    fun t ↦ bitIndicator (fun ω ↦ Y ω (n + t.1.val) t.2.1 t.2.2)
  have hfun : (fun ω ↦ hammingMovingAverage (Y ω) n p) =
      fun ω ↦ ((p : ℝ) * (k : ℝ) * (w : ℝ))⁻¹ * ∑ t : Fin p × Fin k × Fin w, Z t ω := by
    ext ω
    exact hammingMovingAverage_eq_window_sum (Y ω) n p
  rw [hfun, MeasureTheory.integral_const_mul]
  have hint : ∀ t ∈ (Finset.univ : Finset (Fin p × Fin k × Fin w)), Integrable (Z t) μ :=
    fun t _ ↦ (memLp_bitIndicator (μ := μ) (hmeas t)).integrable one_le_two
  rw [integral_finset_sum_real Finset.univ Z hint]
  have hsum : ∑ t : Fin p × Fin k × Fin w, ∫ ω, Z t ω ∂μ =
      (p : ℝ) * (k : ℝ) * (w : ℝ) * (1 / 2) := by
    have hterm : ∀ t : Fin p × Fin k × Fin w, ∫ ω, Z t ω ∂μ = 1 / 2 :=
      fun t ↦ integral_bitIndicator_eq_half (hmeas t) (hfair t)
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    ring
  rw [hsum]
  have hne : (p : ℝ) * (k : ℝ) * (w : ℝ) ≠ 0 := by positivity
  field_simp [hne]

/-- **Section 4 (`main.tex:264`)**: Under the null hypothesis that the $pkw$ output bits in the
moving-average window are fair ($\mathbb{P}(Y_{i,j,b} = 1) = 1/2$) and pairwise independent,
the variance of $\gamma_{n,p}$ is $1 / (4pkw)$. -/
theorem variance_hammingMovingAverage_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k w n p : ℕ} (hp : 0 < p) (hk : 0 < k) (hw : 0 < w)
    (Y : Ω → ℕ → Fin k → (Fin w → ZMod 2))
    (hmeas : ∀ t : Fin p × Fin k × Fin w,
      MeasurableSet {ω | Y ω (n + t.1.val) t.2.1 t.2.2 = 1})
    (hfair : ∀ t : Fin p × Fin k × Fin w,
      μ {ω | Y ω (n + t.1.val) t.2.1 t.2.2 = 1} = (1 : ℝ≥0∞) / 2)
    (hindep : Pairwise fun s t : Fin p × Fin k × Fin w ↦
      IndepFun (bitIndicator fun ω ↦ Y ω (n + s.1.val) s.2.1 s.2.2)
        (bitIndicator fun ω ↦ Y ω (n + t.1.val) t.2.1 t.2.2) μ) :
    ProbabilityTheory.variance (fun ω ↦ hammingMovingAverage (Y ω) n p) μ =
      1 / (4 * (p : ℝ) * (k : ℝ) * (w : ℝ)) := by
  let Z : Fin p × Fin k × Fin w → Ω → ℝ :=
    fun t ↦ bitIndicator (fun ω ↦ Y ω (n + t.1.val) t.2.1 t.2.2)
  have hfun : (fun ω ↦ hammingMovingAverage (Y ω) n p) =
      fun ω ↦ ((p : ℝ) * (k : ℝ) * (w : ℝ))⁻¹ * (∑ t : Fin p × Fin k × Fin w, Z t) ω := by
    ext ω
    rw [Finset.sum_apply]
    exact hammingMovingAverage_eq_window_sum (Y ω) n p
  rw [hfun, ProbabilityTheory.variance_const_mul]
  have hLp : ∀ t ∈ (Finset.univ : Finset (Fin p × Fin k × Fin w)), MemLp (Z t) 2 μ :=
    fun t _ ↦ memLp_bitIndicator (μ := μ) (hmeas t)
  have hpair : Set.Pairwise (Finset.univ : Finset (Fin p × Fin k × Fin w))
      fun s t ↦ IndepFun (Z s) (Z t) μ :=
    fun s _ t _ hst ↦ hindep hst
  rw [ProbabilityTheory.IndepFun.variance_sum hLp hpair]
  have hterm : ∀ t : Fin p × Fin k × Fin w, ProbabilityTheory.variance (Z t) μ = 1 / 4 :=
    fun t ↦ variance_bitIndicator_eq_quarter (hmeas t) (hfair t)
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]
  have hne : (p : ℝ) * (k : ℝ) * (w : ℝ) ≠ 0 := by positivity
  field_simp [hne]

/-- Chebyshev deviation bound for $\gamma_{n,p}$ around its null-hypothesis mean $1/2$:
$\mathbb{P}(|\gamma_{n,p} - 1/2| \ge c) \le 1 / (4 p k w c^2)$ for every $c > 0$. -/
theorem chebyshev_hammingMovingAverage {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k w n p : ℕ} (hp : 0 < p) (hk : 0 < k) (hw : 0 < w)
    (Y : Ω → ℕ → Fin k → (Fin w → ZMod 2))
    (hmeas : ∀ t : Fin p × Fin k × Fin w,
      MeasurableSet {ω | Y ω (n + t.1.val) t.2.1 t.2.2 = 1})
    (hfair : ∀ t : Fin p × Fin k × Fin w,
      μ {ω | Y ω (n + t.1.val) t.2.1 t.2.2 = 1} = (1 : ℝ≥0∞) / 2)
    (hindep : Pairwise fun s t : Fin p × Fin k × Fin w ↦
      IndepFun (bitIndicator fun ω ↦ Y ω (n + s.1.val) s.2.1 s.2.2)
        (bitIndicator fun ω ↦ Y ω (n + t.1.val) t.2.1 t.2.2) μ)
    {c : ℝ} (hc : 0 < c) :
    μ {ω | c ≤ |hammingMovingAverage (Y ω) n p - 1 / 2|} ≤
      ENNReal.ofReal (1 / (4 * (p : ℝ) * (k : ℝ) * (w : ℝ) * c ^ 2)) := by
  let Z : Fin p × Fin k × Fin w → Ω → ℝ :=
    fun t ↦ bitIndicator (fun ω ↦ Y ω (n + t.1.val) t.2.1 t.2.2)
  have hfun : (fun ω ↦ hammingMovingAverage (Y ω) n p) =
      ((p : ℝ) * (k : ℝ) * (w : ℝ))⁻¹ • ∑ t : Fin p × Fin k × Fin w, Z t := by
    ext ω
    rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    exact hammingMovingAverage_eq_window_sum (Y ω) n p
  have hLp : MemLp (fun ω ↦ hammingMovingAverage (Y ω) n p) 2 μ := by
    rw [hfun]
    exact (memLp_finset_sum_real Finset.univ Z
      fun t _ ↦ memLp_bitIndicator (μ := μ) (hmeas t)).const_smul _
  have hmean := integral_hammingMovingAverage_eq_half hp hk hw Y hmeas hfair
  have hvar := variance_hammingMovingAverage_eq hp hk hw Y hmeas hfair hindep
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hLp hc
  rw [hmean, hvar, div_div] at hcheb
  simpa [mul_assoc] using hcheb

/-! ### Canonical i.i.d. uniform product-space instantiation (joint non-vacuity witness) -/

/-- Fair Bernoulli probability measure on `Bool` assigning probability $1/2$ to both `true`
and `false`. -/
noncomputable def fairBoolMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

/-- Product probability measure of independent fair bits indexed by the moving-average window
`Fin p × Fin k × Fin w`. -/
noncomputable def uniformWindowMeasure (p k w : ℕ) :
    Measure ((Fin p × Fin k × Fin w) → Bool) :=
  Measure.pi fun _ ↦ fairBoolMeasure

/-- Canonical output bit sequence reading independent fair bits in the window `[n, n + p)`. -/
def uniformWindowOutputs {p k w : ℕ} (n : ℕ)
    (ω : (Fin p × Fin k × Fin w) → Bool) (i : ℕ) (j : Fin k) (b : Fin w) : ZMod 2 :=
  if h : n ≤ i ∧ i < n + p then
    if ω (⟨i - n, by omega⟩, j, b) then 1 else 0
  else 0

private lemma isProbabilityMeasure_fairBool : IsProbabilityMeasure fairBoolMeasure := by
  unfold fairBoolMeasure
  infer_instance

private lemma fairBoolMeasure_singleton_true :
    fairBoolMeasure {true} = (1 : ℝ≥0∞) / 2 := by
  unfold fairBoolMeasure
  rw [ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton true)]
  simp only [Set.mem_singleton_iff, ↓reduceIte, Bool.false_eq_true, unitInterval.toNNReal]
  have hnn : (⟨(1 : ℝ) / 2, by norm_num⟩ : NNReal) = (2 : NNReal)⁻¹ := by
    ext
    norm_num
  rw [hnn, ENNReal.coe_inv (by norm_num)]
  simp

private lemma uniformWindow_bit_eq {p k w n : ℕ} (t : Fin p × Fin k × Fin w)
    (ω : (Fin p × Fin k × Fin w) → Bool) :
    (uniformWindowOutputs n ω (n + t.1.val) t.2.1 t.2.2 = 1) ↔ ω t = true := by
  have h1 : n ≤ n + t.1.val ∧ n + t.1.val < n + p := ⟨Nat.le_add_right _ _, by omega⟩
  have ht : (⟨n + t.1.val - n, by omega⟩, t.2.1, t.2.2) = t := by
    rcases t with ⟨i, j, b⟩
    simp
  simp only [uniformWindowOutputs, dite_eq_left h1, ht]
  cases ω t <;> simp

private lemma uniformWindow_hypotheses {p k w n : ℕ} :
    (∀ t : Fin p × Fin k × Fin w,
      MeasurableSet {ω : (Fin p × Fin k × Fin w) → Bool |
        uniformWindowOutputs n ω (n + t.1.val) t.2.1 t.2.2 = 1}) ∧
    (∀ t : Fin p × Fin k × Fin w,
      uniformWindowMeasure p k w {ω : (Fin p × Fin k × Fin w) → Bool |
        uniformWindowOutputs n ω (n + t.1.val) t.2.1 t.2.2 = 1} = (1 : ℝ≥0∞) / 2) ∧
    (Pairwise fun s t : Fin p × Fin k × Fin w ↦
      IndepFun
        (bitIndicator fun ω : (Fin p × Fin k × Fin w) → Bool ↦
          uniformWindowOutputs n ω (n + s.1.val) s.2.1 s.2.2)
        (bitIndicator fun ω : (Fin p × Fin k × Fin w) → Bool ↦
          uniformWindowOutputs n ω (n + t.1.val) t.2.1 t.2.2)
        (uniformWindowMeasure p k w)) := by
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBool
  have hset : ∀ t : Fin p × Fin k × Fin w,
      {ω : (Fin p × Fin k × Fin w) → Bool |
        uniformWindowOutputs n ω (n + t.1.val) t.2.1 t.2.2 = 1} =
      (fun ω ↦ ω t) ⁻¹' {true} := by
    intro t
    ext ω
    simp [uniformWindow_bit_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro t
    rw [hset t]
    exact measurableSet_preimage (measurable_pi_apply t) (measurableSet_singleton true)
  · intro t
    rw [hset t]
    have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin p × Fin k × Fin w ↦ fairBoolMeasure) t
    unfold uniformWindowMeasure
    rw [hmp.measure_preimage (measurableSet_singleton true).nullMeasurableSet]
    exact fairBoolMeasure_singleton_true
  · intro s t hst
    let f : (Fin p × Fin k × Fin w) → Bool → ℝ := fun _ b ↦ if b then 1 else 0
    have hind := ProbabilityTheory.iIndepFun_pi
      (μ := fun _ : Fin p × Fin k × Fin w ↦ fairBoolMeasure)
      (X := f) (fun _ ↦ (measurable_of_finite _).aemeasurable)
    have hst_ind := hind.indepFun hst
    have heq : ∀ u : Fin p × Fin k × Fin w,
        (bitIndicator fun ω : (Fin p × Fin k × Fin w) → Bool ↦
          uniformWindowOutputs n ω (n + u.1.val) u.2.1 u.2.2) =
        fun ω ↦ f u (ω u) := by
      intro u
      ext ω
      simp only [bitIndicator, f, uniformWindow_bit_eq]
    rw [heq s, heq t]
    exact hst_ind

/-- Unconditional intended-domain witness: on the canonical i.i.d. uniform product space of
$pkw$ fair bits, the expectation of $\gamma_{n,p}$ equals $1/2$ for all $p, k, w > 0$. -/
theorem integral_hammingMovingAverage_uniform_eq_half {p k w : ℕ}
    (hp : 0 < p) (hk : 0 < k) (hw : 0 < w) (n : ℕ) :
    ∫ ω, hammingMovingAverage (uniformWindowOutputs n ω) n p ∂(uniformWindowMeasure p k w) =
      1 / 2 := by
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBool
  have : IsProbabilityMeasure (uniformWindowMeasure p k w) := by
    unfold uniformWindowMeasure; infer_instance
  obtain ⟨hmeas, hfair, _⟩ := uniformWindow_hypotheses (p := p) (k := k) (w := w) (n := n)
  exact integral_hammingMovingAverage_eq_half hp hk hw (uniformWindowOutputs n) hmeas hfair

/-- Unconditional intended-domain witness: on the canonical i.i.d. uniform product space of
$pkw$ fair bits, the variance of $\gamma_{n,p}$ equals $1 / (4pkw)$ for all $p, k, w > 0$. -/
theorem variance_hammingMovingAverage_uniform_eq {p k w : ℕ}
    (hp : 0 < p) (hk : 0 < k) (hw : 0 < w) (n : ℕ) :
    ProbabilityTheory.variance
        (fun ω ↦ hammingMovingAverage (uniformWindowOutputs n ω) n p)
        (uniformWindowMeasure p k w) =
      1 / (4 * (p : ℝ) * (k : ℝ) * (w : ℝ)) := by
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBool
  have : IsProbabilityMeasure (uniformWindowMeasure p k w) := by
    unfold uniformWindowMeasure; infer_instance
  obtain ⟨hmeas, hfair, hindep⟩ := uniformWindow_hypotheses (p := p) (k := k) (w := w) (n := n)
  exact variance_hammingMovingAverage_eq hp hk hw (uniformWindowOutputs n) hmeas hfair hindep

end Papers.arxiv_2101_11350
