module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jahan Claes, Wim van Dam, "Instance
   Independence of Single Layer Quantum Approximate Optimization Algorithm on Mixed-Spin Models
   at Infinite Size", arXiv:2102.12043, https://arxiv.org/abs/2102.12043, DOI:
   https://doi.org/10.22331/q-2021-09-15-542. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12043.Asymptotics
public import Papers.arxiv_2102_12043.MomentGenerating
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Infinite-Size Moments, Concentration of Measure, and Instance Independence

This module proves the main theorems of Jahan Claes and Wim van Dam, *Instance Independence of
Single Layer Quantum Approximate Optimization Algorithm on Mixed-Spin Models at Infinite Size*
(`arXiv:2102.12043`, Section 3.1 and Sections 4.6–4.9):

- `tendsto_sketchPowerSum`: the `k`-th sketch power sum converges to `(limitingEnergy d σ β γ)^k`
  as `n → ∞` (Sections 4.6–4.9).
- `tendsto_expected_mth_moment` and `tendsto_expected_mth_moment_of_hasLaw`: for every `m : ℕ`,
  `lim_{n → ∞} 𝔼_J[⟨(H/n)^m⟩] = (lim_{n → ∞} 𝔼_J[⟨H/n⟩])^m = (limitingEnergy d σ β γ)^m`
  (Eq. `eq:mthMomentResult`, lines 148 & 560).
- `tendsto_expected_first_moment` and `tendsto_expected_second_moment`: the `m = 1` and `m = 2`
  specializations (Eqs. `eq:firstMomentResult` and `eq:SecondMomentResult`, lines 113 & 126).
- `total_variance_decomposition`: exact finite-`n` decomposition of the total variance into the
  average quantum measurement variance and the disorder variance across instances
  (Eq. `eq:TotalVariance`, line 132).
- `tendsto_expected_quantum_variance_zero`: concentration of measure
  `lim_{n → ∞} 𝔼_J[⟨(H/n)^2⟩ - ⟨H/n⟩^2] = 0` (line 143).
- `tendsto_variance_expected_energy_zero`, `tendsto_L2_expected_energy`, and
  `tendsto_prob_expected_energy`: instance independence `lim_{n → ∞} Var_J[⟨H/n⟩] = 0`, `L^2`
  convergence, and convergence in probability of `⟨H/n⟩` to `limitingEnergy d σ β γ` (line 144).
-/

public section

namespace Papers.arxiv_2102_12043

open scoped BigOperators
open Complex Filter MeasureTheory ProbabilityTheory Topology

/-! ### Sketch power sums and their infinite-size limit (Sections 4.6–4.9) -/

/-- The `k`-th power sum `(-i)^k ∑_{m ∈ validSketches n} C(n; m) e^G F^k ∏ Q` appearing in the
exact finite-`n` moment formula `expected_moment_eq_sketch_sum`. -/
noncomputable def sketchPowerSum (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ) (k n : ℕ) : ℂ :=
  (-Complex.I) ^ k * ∑ ms ∈ validSketches n,
    ((Nat.multinomial Finset.univ ms : ℕ) : ℂ) *
      Complex.exp (sketchExpG d σ γ n ms) *
      (sketchExpF d σ γ n ms) ^ k *
      ∏ p : SketchLabel, qWeight β p ^ ms p

private abbrev fIndex (d : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 d).sigma degTriples

private noncomputable def fTermCoeff (σ : ℕ → ℝ) (γ : ℝ) (x : Σ _ : ℕ, ℕ × ℕ × ℕ) : ℂ :=
  Complex.I * (γ : ℂ) * (((σ x.1) ^ 2 : ℝ) : ℂ) * (fCoeff x.1 x.2.1 x.2.2.1 x.2.2.2 : ℂ)

private lemma mem_fIndex_le {d : ℕ} {x : Σ _ : ℕ, ℕ × ℕ × ℕ} (hx : x ∈ fIndex d) :
    x.2.1 + x.2.2.1 + x.2.2.2 ≤ x.1 := by
  have hx' := (Finset.mem_sigma.mp hx).2
  exact mem_degTriples_iff.mp hx'

private lemma neg_I_mul_sketchExpF_eq_sum {n : ℕ} (hn : 0 < n) (d : ℕ) (σ : ℕ → ℝ) (γ : ℝ)
    {ms : Sketch} (hms : ms ∈ validSketches n) :
    (-Complex.I) * sketchExpF d σ γ n ms =
      ∑ x ∈ fIndex d,
        fTermCoeff σ γ x *
          (((n : ℝ) ^ (x.1 - x.2.2.2))⁻¹ : ℂ) *
          (((ms (false, true) : ℤ) - (ms (true, false) : ℤ) : ℤ) : ℂ) ^ x.2.1 *
          (((ms (false, false) : ℤ) - (ms (true, true) : ℤ) : ℤ) : ℂ) ^ x.2.2.1 := by
  rw [sketchExpF_eq_neg_sum]
  have hneg : (-Complex.I) * -(∑ q ∈ Finset.Icc 1 d,
      (((γ * fSketch q ms * ((σ q) ^ 2 / (n : ℝ) ^ q) : ℝ) : ℂ))) =
      ∑ q ∈ Finset.Icc 1 d, Complex.I *
        (((γ * fSketch q ms * ((σ q) ^ 2 / (n : ℝ) ^ q) : ℝ) : ℂ)) := by
    rw [mul_neg, neg_mul, neg_neg, Finset.mul_sum]
  rw [hneg, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [fSketch_eq_sum_fCoeff hms]
  simp only [Finset.mul_sum, Finset.sum_mul, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hle : t.1 + t.2.1 + t.2.2 ≤ q := mem_degTriples_iff.mp ht
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpow : (n : ℂ) ^ q = (n : ℂ) ^ t.2.2 * (n : ℂ) ^ (q - t.2.2) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : t.2.2 ≤ q)]
  dsimp only [fTermCoeff]
  push_cast
  rw [hpow]
  field_simp [hn0]

/-- Expansion of `sketchPowerSum d σ β γ k n` as a finite linear combination of `sketchSumT`
terms (Section 4.3 & 4.9). -/
private lemma sketchPowerSum_eq_sum_T {n : ℕ} (hn : 0 < n) (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ) (k : ℕ) :
    sketchPowerSum d σ β γ k n =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin k ↦ fIndex d),
        (∏ i : Fin k, fTermCoeff σ γ (p i)) *
          sketchSumT d σ β γ
            (∑ i : Fin k, (p i).2.1)
            (∑ i : Fin k, (p i).2.2.1)
            (∑ i : Fin k, ((p i).1 - (p i).2.2.2)) n := by
  rw [sketchPowerSum, Finset.mul_sum]
  have hms : ∀ ms ∈ validSketches n,
      (-Complex.I) ^ k *
          (((Nat.multinomial Finset.univ ms : ℕ) : ℂ) *
            Complex.exp (sketchExpG d σ γ n ms) *
            (sketchExpF d σ γ n ms) ^ k *
            ∏ p : SketchLabel, qWeight β p ^ ms p) =
        ∑ p ∈ Fintype.piFinset (fun _ : Fin k ↦ fIndex d),
          (∏ i : Fin k, fTermCoeff σ γ (p i)) *
            ((((n : ℝ) ^ (∑ i : Fin k, ((p i).1 - (p i).2.2.2)))⁻¹ : ℂ) *
              (((Nat.multinomial Finset.univ ms : ℕ) : ℂ) *
                Complex.exp (sketchExpG d σ γ n ms) *
                (((ms (false, true) : ℤ) - (ms (true, false) : ℤ) : ℤ) : ℂ) ^
                  (∑ i : Fin k, (p i).2.1) *
                (((ms (false, false) : ℤ) - (ms (true, true) : ℤ) : ℤ) : ℂ) ^
                  (∑ i : Fin k, (p i).2.2.1) *
                ∏ q : SketchLabel, qWeight β q ^ ms q)) := by
    intro ms hms_mem
    have hpowF : (-Complex.I) ^ k * (sketchExpF d σ γ n ms) ^ k =
        ∑ p ∈ Fintype.piFinset (fun _ : Fin k ↦ fIndex d),
          (∏ i : Fin k, fTermCoeff σ γ (p i)) *
            (((n : ℝ) ^ (∑ i : Fin k, ((p i).1 - (p i).2.2.2)))⁻¹ : ℂ) *
            (((ms (false, true) : ℤ) - (ms (true, false) : ℤ) : ℤ) : ℂ) ^
              (∑ i : Fin k, (p i).2.1) *
            (((ms (false, false) : ℤ) - (ms (true, true) : ℤ) : ℤ) : ℂ) ^
              (∑ i : Fin k, (p i).2.2.1) := by
      rw [← mul_pow, neg_I_mul_sketchExpF_eq_sum hn d σ γ hms_mem, Finset.sum_pow']
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hinv : ∏ i : Fin k, (((n : ℝ) ^ ((p i).1 - (p i).2.2.2))⁻¹ : ℂ) =
          (((n : ℝ) ^ (∑ i : Fin k, ((p i).1 - (p i).2.2.2)))⁻¹ : ℂ) := by
        rw [Finset.prod_inv_distrib]
        congr 1
        push_cast
        exact Finset.prod_pow_eq_pow_sum Finset.univ (fun i ↦ ((p i).1 - (p i).2.2.2)) (n : ℂ)
      rw [hinv]
    calc
      (-Complex.I) ^ k *
          (((Nat.multinomial Finset.univ ms : ℕ) : ℂ) *
            Complex.exp (sketchExpG d σ γ n ms) *
            (sketchExpF d σ γ n ms) ^ k *
            ∏ p : SketchLabel, qWeight β p ^ ms p)
        = ((-Complex.I) ^ k * (sketchExpF d σ γ n ms) ^ k) *
            (((Nat.multinomial Finset.univ ms : ℕ) : ℂ) *
              Complex.exp (sketchExpG d σ γ n ms) *
              ∏ p : SketchLabel, qWeight β p ^ ms p) := by ring
      _ = (∑ p ∈ Fintype.piFinset (fun _ : Fin k ↦ fIndex d),
            (∏ i : Fin k, fTermCoeff σ γ (p i)) *
              (((n : ℝ) ^ (∑ i : Fin k, ((p i).1 - (p i).2.2.2)))⁻¹ : ℂ) *
              (((ms (false, true) : ℤ) - (ms (true, false) : ℤ) : ℤ) : ℂ) ^
                (∑ i : Fin k, (p i).2.1) *
              (((ms (false, false) : ℤ) - (ms (true, true) : ℤ) : ℤ) : ℂ) ^
                (∑ i : Fin k, (p i).2.2.1)) *
            (((Nat.multinomial Finset.univ ms : ℕ) : ℂ) *
              Complex.exp (sketchExpG d σ γ n ms) *
              ∏ p : SketchLabel, qWeight β p ^ ms p) := by rw [hpowF]
      _ = _ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [Finset.sum_congr rfl hms, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sketchSumT_eq_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ms _ ↦ ?_
  rw [sketchExpG_eq_neg_sum]

private lemma I_mul_neg_I_pow_of_odd {a : ℕ} (ha : Odd a) :
    Complex.I * (-Complex.I) ^ a = ((-1 : ℝ) ^ ((a - 1) / 2) : ℂ) := by
  rcases ha with ⟨j, rfl⟩
  have hdiv : (2 * j + 1 - 1) / 2 = j := by omega
  rw [hdiv, pow_succ, pow_mul]
  have hsq : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
  rw [hsq]
  have hII : Complex.I * (-Complex.I) = 1 := by
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  push_cast
  linear_combination ((-1 : ℂ) ^ j) * hII

private lemma sum_fIndex_sketchSumTLimit (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ) :
    ∑ x ∈ fIndex d,
        fTermCoeff σ γ x * sketchSumTLimit d σ β γ x.2.1 x.2.2.1 (x.1 - x.2.2.2) =
      ((limitingEnergy d σ β γ : ℝ) : ℂ) := by
  rw [Finset.sum_sigma, limitingEnergy_eq_sum]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  -- In `degTriples q`, only triples `(a, q - a, 0)` with `Odd a` contribute
  have hinner : ∀ t ∈ degTriples q,
      fTermCoeff σ γ ⟨q, t⟩ * sketchSumTLimit d σ β γ t.1 t.2.1 (q - t.2.2) =
        if t.2.2 = 0 ∧ t.1 + t.2.1 = q ∧ Odd t.1 then
          2 * (γ : ℂ) * ((σ q) ^ 2 : ℂ) *
            ((((-1 : ℝ) ^ ((t.1 - 1) / 2) /
                ((Nat.factorial t.1 : ℝ) * (Nat.factorial (q - t.1) : ℝ))) *
              Real.exp (-2 * γ ^ 2 * (t.1 : ℝ) * mixtureDerivOne d σ) *
              (Real.sin (2 * β)) ^ t.1 * (Real.cos (2 * β)) ^ (q - t.1) : ℝ) : ℂ)
        else 0 := by
    intro t ht
    have hle : t.1 + t.2.1 + t.2.2 ≤ q := mem_degTriples_iff.mp ht
    by_cases heq : t.1 + t.2.1 = q - t.2.2
    · have hsum : t.1 + t.2.1 + t.2.2 = q := by omega
      rw [sketchSumTLimit_of_eq d σ β γ heq]
      dsimp only [fTermCoeff]
      rw [fCoeff_top_degree hsum]
      by_cases hc : t.2.2 = 0 ∧ Odd t.1
      · rcases hc with ⟨hc0, hodd⟩
        have hb : t.2.1 = q - t.1 := by omega
        have hq_eq : t.1 + (q - t.1) = q := by omega
        simp only [hc0, hodd, hb, hq_eq, and_self, ↓reduceIte]
        have hI := I_mul_neg_I_pow_of_odd hodd
        push_cast
        have hexp_eq : Complex.exp (-2 * (t.1 : ℂ) * (γ : ℂ) ^ 2 * (mixtureDerivOne d σ : ℂ)) =
            Complex.exp (-2 * (γ : ℂ) ^ 2 * (t.1 : ℂ) * (mixtureDerivOne d σ : ℂ)) := by
          congr 1; ring
        rw [hexp_eq]
        have hI' : Complex.I * (-Complex.I) ^ t.1 = (-1 : ℂ) ^ ((t.1 - 1) / 2) := by
          simpa using hI
        linear_combination ((γ : ℂ) * (σ q : ℂ) ^ 2 *
          (2 / ((Nat.factorial t.1 : ℂ) * (Nat.factorial (q - t.1) : ℂ))) *
          Complex.exp (-2 * (γ : ℂ) ^ 2 * (t.1 : ℂ) * (mixtureDerivOne d σ : ℂ)) *
          Complex.sin (2 * (β : ℂ)) ^ t.1 * Complex.cos (2 * (β : ℂ)) ^ (q - t.1)) * hI'
      · have hnot : ¬ (t.2.2 = 0 ∧ t.1 + t.2.1 = q ∧ Odd t.1) := by
          intro ⟨h1, _, h3⟩; exact hc ⟨h1, h3⟩
        simp [hc, hnot]
    · have hnot : ¬ (t.2.2 = 0 ∧ t.1 + t.2.1 = q ∧ Odd t.1) := by
        intro ⟨h1, h2, _⟩; apply heq; omega
      simp [sketchSumTLimit_of_ne d σ β γ heq, hnot]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun t _ ↦ t.1) ?_ ?_ ?_ ?_
  · intro t ht
    rcases Finset.mem_filter.mp ht with ⟨_, _, hsum, hodd⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.zero_le _, by omega⟩, hodd⟩
  · intro t₁ ht₁ t₂ ht₂ hEq
    rcases Finset.mem_filter.mp ht₁ with ⟨_, hc1, hs1, _⟩
    rcases Finset.mem_filter.mp ht₂ with ⟨_, hc2, hs2, _⟩
    exact Prod.ext hEq (Prod.ext (by omega) (hc1.trans hc2.symm))
  · intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haIcc, hodd⟩
    have haq : a ≤ q := (Finset.mem_Icc.mp haIcc).2
    refine ⟨(a, q - a, 0), ?_, rfl⟩
    rw [Finset.mem_filter, mem_degTriples_iff]
    dsimp only
    exact ⟨by omega, rfl, by omega, hodd⟩
  · intro t _
    rw [mixtureDerivOne_eq_sum]
    push_cast
    ring

/-- The `k`-th sketch power sum converges to `(limitingEnergy d σ β γ)^k` as `n → ∞`
(Sections 4.6–4.9). -/
theorem tendsto_sketchPowerSum (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ sketchPowerSum d σ β γ k n) atTop
      (𝓝 (((limitingEnergy d σ β γ : ℝ) : ℂ) ^ k)) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      sketchPowerSum d σ β γ k n =
        ∑ p ∈ Fintype.piFinset (fun _ : Fin k ↦ fIndex d),
          (∏ i : Fin k, fTermCoeff σ γ (p i)) *
            sketchSumT d σ β γ
              (∑ i : Fin k, (p i).2.1)
              (∑ i : Fin k, (p i).2.2.1)
              (∑ i : Fin k, ((p i).1 - (p i).2.2.2)) n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact sketchPowerSum_eq_sum_T hn d σ β γ k
  have hlim : Tendsto (fun n : ℕ ↦
      ∑ p ∈ Fintype.piFinset (fun _ : Fin k ↦ fIndex d),
        (∏ i : Fin k, fTermCoeff σ γ (p i)) *
          sketchSumT d σ β γ
            (∑ i : Fin k, (p i).2.1)
            (∑ i : Fin k, (p i).2.2.1)
            (∑ i : Fin k, ((p i).1 - (p i).2.2.2)) n) atTop
      (𝓝 (∑ p ∈ Fintype.piFinset (fun _ : Fin k ↦ fIndex d),
        (∏ i : Fin k, fTermCoeff σ γ (p i)) *
          sketchSumTLimit d σ β γ
            (∑ i : Fin k, (p i).2.1)
            (∑ i : Fin k, (p i).2.2.1)
            (∑ i : Fin k, ((p i).1 - (p i).2.2.2)))) := by
    refine tendsto_finsetSum _ fun p hp ↦ tendsto_const_nhds.mul ?_
    refine tendsto_sketchSumT d σ β γ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : p i ∈ fIndex d := Fintype.mem_piFinset.mp hp i
    have hle := mem_fIndex_le hi
    omega
  have hval : ∑ p ∈ Fintype.piFinset (fun _ : Fin k ↦ fIndex d),
        (∏ i : Fin k, fTermCoeff σ γ (p i)) *
          sketchSumTLimit d σ β γ
            (∑ i : Fin k, (p i).2.1)
            (∑ i : Fin k, (p i).2.2.1)
            (∑ i : Fin k, ((p i).1 - (p i).2.2.2)) =
      ((limitingEnergy d σ β γ : ℝ) : ℂ) ^ k := by
    rw [← sum_fIndex_sketchSumTLimit d σ β γ, Finset.sum_pow']
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    refine sketchSumTLimit_sum Finset.univ d σ β γ _ _ _ fun i _ ↦ ?_
    have hle := mem_fIndex_le (Fintype.mem_piFinset.mp hp i)
    omega
  rw [hval] at hlim
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

/-- The quadratic-in-`λ` MGF coefficient `sketchExpC d σ n` vanishes as `n → ∞` (order `O(1/n)`). -/
theorem tendsto_sketchExpC_zero (d : ℕ) (σ : ℕ → ℝ) :
    Tendsto (fun n : ℕ ↦ sketchExpC d σ n) atTop (𝓝 0) := by
  have hreal : Tendsto (fun n : ℕ ↦
      -∑ q ∈ Finset.Icc 1 d,
        ((Nat.choose n q : ℕ) : ℝ) * ((σ q) ^ 2 / (2 * (n : ℝ) ^ (q + 1)))) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n : ℕ ↦
        ∑ q ∈ Finset.Icc 1 d,
          ((Nat.choose n q : ℕ) : ℝ) * ((σ q) ^ 2 / (2 * (n : ℝ) ^ (q + 1)))) atTop
        (𝓝 (∑ _q ∈ Finset.Icc 1 d, (0 : ℝ))) := by
      refine tendsto_finsetSum _ fun q _ ↦ ?_
      have hrew : ∀ n : ℕ,
          ((Nat.choose n q : ℕ) : ℝ) * ((σ q) ^ 2 / (2 * (n : ℝ) ^ (q + 1))) =
            ((σ q) ^ 2 / 2) * ((Nat.choose (n - 0) q : ℝ) / (n : ℝ) ^ (q + 1)) := by
        intro n; simp only [Nat.sub_zero]; ring
      simp_rw [hrew]
      simpa using tendsto_const_nhds (x := (σ q) ^ 2 / 2).mul
        (tendsto_choose_sub_div_pow_of_lt 0 (Nat.lt_succ_self q))
    simpa using hsum.neg
  have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  rw [Complex.ofReal_zero] at hC
  refine hC.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [sketchExpC_eq_neg_sum, Complex.ofReal_neg, Complex.ofReal_sum]

/-! ### Main theorems: infinite-size moments (Eqs. `eq:firstMomentResult`, `eq:SecondMomentResult`,
`eq:mthMomentResult`) -/

/-- Exact moment equality between any probability space carrying independent centered Gaussian
couplings `J_S ~ N(0, σ_{|S|}^2)` and the canonical `couplingMeasure n d σ`. -/
theorem expected_moment_eq_couplingMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (d : ℕ) (σ : ℕ → ℝ)
    {J : SpinSubset n d → Ω → ℝ}
    (hIndep : iIndepFun J P)
    (hLaw : ∀ S : SpinSubset n d,
      HasLaw (J S) (gaussianReal 0 (Real.toNNReal ((σ S.1.card) ^ 2))) P)
    (β γ : ℝ) (m : ℕ) :
    ∫ ω, qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J S ω)) β γ)
        ((scaledHamiltonian n d (fun S ↦ J S ω)) ^ m) ∂P =
      ∫ J', qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d J') β γ)
        ((scaledHamiltonian n d J') ^ m) ∂(couplingMeasure n d σ) := by
  apply Complex.ofReal_injective
  rw [← expected_moment_eq_iteratedDeriv_mgf_of_hasLaw σ hLaw β γ m,
    ← expected_moment_eq_iteratedDeriv_mgf σ β γ m]
  congr 1
  have hmgf : (fun lam : ℝ ↦
      ∫ ω, qaoaExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J S ω)) β γ)
        (NormedSpace.exp ((Complex.I * (lam : ℂ)) •
          scaledHamiltonian n d (fun S ↦ J S ω))) ∂P) =
      (fun lam : ℝ ↦
        ∫ J', qaoaExpect (qaoaState n (mixedSpinHamiltonian n d J') β γ)
          (NormedSpace.exp ((Complex.I * (lam : ℂ)) • scaledHamiltonian n d J'))
          ∂(couplingMeasure n d σ)) := by
    ext lam
    rw [expected_mgf_eq_sketchMGF_of_hasLaw hn σ hIndep hLaw β γ lam,
      expected_mgf_eq_sketchMGF hn σ β γ lam]
  rw [hmgf]

/-- **Main Theorem (`eq:mthMomentResult`)**: For every `m : ℕ`, the disorder-averaged `m`-th
quantum moment `𝔼_J[⟨(H/n)^m⟩]` converges as `n → ∞` to `(limitingEnergy d σ β γ)^m`
(Section 3.1 Eq. `eq:mthMomentResult`, line 148; Section 4.9, line 560). -/
theorem tendsto_expected_mth_moment (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ) (m : ℕ) :
    Tendsto (fun n : ℕ ↦
      ∫ J, qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d J) β γ)
        ((scaledHamiltonian n d J) ^ m) ∂(couplingMeasure n d σ))
      atTop (𝓝 ((limitingEnergy d σ β γ) ^ m)) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      ((∫ J, qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d J) β γ)
          ((scaledHamiltonian n d J) ^ m) ∂(couplingMeasure n d σ) : ℝ) : ℂ) =
        ∑ r ∈ Finset.range (m / 2 + 1),
          ((-Complex.I) ^ (2 * r) *
            ((Nat.factorial m : ℂ) / ((Nat.factorial (m - 2 * r) : ℂ) * (Nat.factorial r : ℂ))) *
            (sketchExpC d σ n) ^ r) *
          sketchPowerSum d σ β γ (m - 2 * r) n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [expected_moment_eq_sketch_sum hn d σ β γ m]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have h2r : 2 * r ≤ m := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      omega
    rw [sketchPowerSum]
    have hpowI : (-Complex.I) ^ m = (-Complex.I) ^ (2 * r) * (-Complex.I) ^ (m - 2 * r) := by
      rw [← pow_add, Nat.add_sub_of_le h2r]
    rw [hpowI]
    ring
  have hterm : ∀ r ∈ Finset.range (m / 2 + 1),
      Tendsto (fun n : ℕ ↦
        ((-Complex.I) ^ (2 * r) *
          ((Nat.factorial m : ℂ) / ((Nat.factorial (m - 2 * r) : ℂ) * (Nat.factorial r : ℂ))) *
          (sketchExpC d σ n) ^ r) *
        sketchPowerSum d σ β γ (m - 2 * r) n) atTop
        (𝓝 (if r = 0 then ((limitingEnergy d σ β γ : ℝ) : ℂ) ^ m else 0)) := by
    intro r _
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
        mul_one, one_mul, ↓reduceIte]
      have hfac : (Nat.factorial m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      simpa [div_self hfac] using tendsto_sketchPowerSum d σ β γ m
    · simp only [hr0, ↓reduceIte]
      have hCpow : Tendsto (fun n : ℕ ↦ (sketchExpC d σ n) ^ r) atTop (𝓝 0) := by
        have h := (tendsto_sketchExpC_zero d σ).pow r
        rwa [zero_pow hr0] at h
      have hlim := (tendsto_const_nhds
        (x := (-Complex.I) ^ (2 * r) *
          ((Nat.factorial m : ℂ) /
            ((Nat.factorial (m - 2 * r) : ℂ) * (Nat.factorial r : ℂ)))).mul hCpow).mul
        (tendsto_sketchPowerSum d σ β γ (m - 2 * r))
      simpa using hlim
  have hsum := tendsto_finsetSum (Finset.range (m / 2 + 1)) hterm
  have hval : ∑ r ∈ Finset.range (m / 2 + 1),
      (if r = 0 then ((limitingEnergy d σ β γ : ℝ) : ℂ) ^ m else 0) =
      ((limitingEnergy d σ β γ : ℝ) : ℂ) ^ m := by
    simp
  rw [hval] at hsum
  have hC := hsum.congr' (hev.mono fun _ h ↦ h.symm)
  have hR := Complex.continuous_re.continuousAt.tendsto.comp hC
  simpa only [Function.comp_def, Complex.ofReal_re, ← Complex.ofReal_pow] using hR

/-- **Main Theorem (`eq:firstMomentResult`)**: Infinite-size limit of the expected depth-1 QAOA
energy per spin `𝔼_J[⟨H/n⟩]` (Section 3.1 Eq. `eq:firstMomentResult`, line 113). -/
theorem tendsto_expected_first_moment (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ) :
    Tendsto (fun n : ℕ ↦
      ∫ J, qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d J) β γ)
        (scaledHamiltonian n d J) ∂(couplingMeasure n d σ))
      atTop (𝓝 (limitingEnergy d σ β γ)) := by
  simpa only [pow_one] using tendsto_expected_mth_moment d σ β γ 1

/-- **Main Theorem (`eq:SecondMomentResult`)**: Infinite-size limit of the expected squared
energy per spin `𝔼_J[⟨(H/n)^2⟩]` (Section 3.1 Eq. `eq:SecondMomentResult`, line 126). -/
theorem tendsto_expected_second_moment (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ) :
    Tendsto (fun n : ℕ ↦
      ∫ J, qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d J) β γ)
        ((scaledHamiltonian n d J) ^ 2) ∂(couplingMeasure n d σ))
      atTop (𝓝 ((limitingEnergy d σ β γ) ^ 2)) :=
  tendsto_expected_mth_moment d σ β γ 2

/-- **Main Theorem (`eq:mthMomentResult`, general probability spaces)**: For any sequence of
probability spaces `(Ω n, P n)` carrying independent centered Gaussian couplings
`J n S ~ N(0, σ_{|S|}^2)`, `lim_{n → ∞} 𝔼[⟨(H/n)^m⟩] = (limitingEnergy d σ β γ)^m`. -/
theorem tendsto_expected_mth_moment_of_hasLaw
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (d : ℕ) (σ : ℕ → ℝ)
    (J : ∀ n, SpinSubset n d → Ω n → ℝ)
    (hIndep : ∀ n, iIndepFun (J n) (P n))
    (hLaw : ∀ n (S : SpinSubset n d),
      HasLaw (J n S) (gaussianReal 0 (Real.toNNReal ((σ S.1.card) ^ 2))) (P n))
    (β γ : ℝ) (m : ℕ) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J n S ω)) β γ)
        ((scaledHamiltonian n d (fun S ↦ J n S ω)) ^ m) ∂(P n))
      atTop (𝓝 ((limitingEnergy d σ β γ) ^ m)) := by
  refine (tendsto_expected_mth_moment d σ β γ m).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (expected_moment_eq_couplingMeasure hn d σ (hIndep n) (hLaw n) β γ m).symm

/-! ### Total variance decomposition, concentration of measure, and instance independence -/

/-- **Total Variance Decomposition (`eq:TotalVariance`, line 132)**: On any probability space
with Gaussian couplings `J_S ~ N(0, σ_{|S|}^2)`, the total energy variance splits as
`𝔼[⟨(H/n)^2⟩] - (𝔼[⟨H/n⟩])^2 = 𝔼[⟨(H/n)^2⟩ - ⟨H/n⟩^2] + Var[⟨H/n⟩]`. -/
theorem total_variance_decomposition {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (σ : ℕ → ℝ) {J : SpinSubset n d → Ω → ℝ}
    (hLaw : ∀ S : SpinSubset n d,
      HasLaw (J S) (gaussianReal 0 (Real.toNNReal ((σ S.1.card) ^ 2))) P)
    (β γ : ℝ) :
    (∫ ω, qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J S ω)) β γ)
        ((scaledHamiltonian n d (fun S ↦ J S ω)) ^ 2) ∂P) -
      (∫ ω, qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J S ω)) β γ)
        (scaledHamiltonian n d (fun S ↦ J S ω)) ∂P) ^ 2 =
      (∫ ω, (qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J S ω)) β γ)
          ((scaledHamiltonian n d (fun S ↦ J S ω)) ^ 2) -
        (qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J S ω)) β γ)
          (scaledHamiltonian n d (fun S ↦ J S ω))) ^ 2) ∂P) +
      variance (fun ω ↦ qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J S ω)) β γ)
        (scaledHamiltonian n d (fun S ↦ J S ω))) P := by
  let X : Ω → ℝ := fun ω ↦
    qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J S ω)) β γ)
      (scaledHamiltonian n d (fun S ↦ J S ω))
  let Y : Ω → ℝ := fun ω ↦
    qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J S ω)) β γ)
      ((scaledHamiltonian n d (fun S ↦ J S ω)) ^ 2)
  have hX2 : MemLp X 2 P := by
    simpa only [X, pow_one, ENNReal.coe_ofNat] using
      memLp_qaoaRealExpect_pow_of_hasLaw σ hLaw β γ 1 2
  have hY1 : Integrable Y P :=
    (memLp_qaoaRealExpect_pow_of_hasLaw σ hLaw β γ 2 1).integrable le_rfl
  have hXsq : Integrable (fun ω ↦ (X ω) ^ 2) P := hX2.integrable_sq
  have hvar : variance X P = (∫ ω, (X ω) ^ 2 ∂P) - (∫ ω, X ω ∂P) ^ 2 :=
    ProbabilityTheory.variance_eq_sub hX2
  change (∫ ω, Y ω ∂P) - (∫ ω, X ω ∂P) ^ 2 =
    (∫ ω, (Y ω - (X ω) ^ 2) ∂P) + variance X P
  rw [integral_sub hY1 hXsq, hvar]
  ring

private lemma expected_quantum_variance_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} (J : SpinSubset n d → Ω → ℝ) (β γ : ℝ) :
    0 ≤ ∫ ω, (qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J S ω)) β γ)
        ((scaledHamiltonian n d (fun S ↦ J S ω)) ^ 2) -
      (qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J S ω)) β γ)
        (scaledHamiltonian n d (fun S ↦ J S ω))) ^ 2) ∂P := by
  refine integral_nonneg fun ω ↦ ?_
  have hψ := norm_qaoaState n (mixedSpinHamiltonian_isHermitian n d (fun S ↦ J S ω)) β γ
  have h1 := scaledHamiltonian_pow_eq_diagonal n d (fun S ↦ J S ω) 1
  have h2 := scaledHamiltonian_pow_eq_diagonal n d (fun S ↦ J S ω) 2
  simp only [pow_one] at h1
  rw [h2, h1]
  exact qaoa_quantum_variance_nonneg hψ (fun z ↦ mixedSpinEnergy n d (fun S ↦ J S ω) z / (n : ℝ))

/-- **Concentration of Measure (Section 3.1, line 143, general probability spaces)**: The
disorder-averaged quantum measurement variance `𝔼[⟨(H/n)^2⟩ - ⟨H/n⟩^2]` vanishes as `n → ∞`. -/
theorem tendsto_expected_quantum_variance_zero_of_hasLaw
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (d : ℕ) (σ : ℕ → ℝ)
    (J : ∀ n, SpinSubset n d → Ω n → ℝ)
    (hIndep : ∀ n, iIndepFun (J n) (P n))
    (hLaw : ∀ n (S : SpinSubset n d),
      HasLaw (J n S) (gaussianReal 0 (Real.toNNReal ((σ S.1.card) ^ 2))) (P n))
    (β γ : ℝ) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, (qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J n S ω)) β γ)
          ((scaledHamiltonian n d (fun S ↦ J n S ω)) ^ 2) -
        (qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J n S ω)) β γ)
          (scaledHamiltonian n d (fun S ↦ J n S ω))) ^ 2) ∂(P n))
      atTop (𝓝 0) := by
  have htot : Tendsto (fun n : ℕ ↦
      (∫ ω, qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J n S ω)) β γ)
          ((scaledHamiltonian n d (fun S ↦ J n S ω)) ^ 2) ∂(P n)) -
      (∫ ω, qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J n S ω)) β γ)
          (scaledHamiltonian n d (fun S ↦ J n S ω)) ∂(P n)) ^ 2) atTop (𝓝 0) := by
    have h1 := tendsto_expected_mth_moment_of_hasLaw P d σ J hIndep hLaw β γ 1
    have h2 := tendsto_expected_mth_moment_of_hasLaw P d σ J hIndep hLaw β γ 2
    simp only [pow_one] at h1
    simpa only [sub_self] using h2.sub (h1.pow 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htot ?_ ?_
  · intro n
    exact expected_quantum_variance_nonneg (J n) β γ
  · intro n
    have hdec := total_variance_decomposition σ (hLaw n) β γ
    have hv := ProbabilityTheory.variance_nonneg
      (fun ω ↦ qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J n S ω)) β γ)
        (scaledHamiltonian n d (fun S ↦ J n S ω))) (P n)
    linarith

/-- **Instance Independence (Section 3.1, line 144, general probability spaces)**: The variance
across random disorder instances `Var[⟨H/n⟩]` vanishes as `n → ∞`. -/
theorem tendsto_variance_expected_energy_zero_of_hasLaw
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (d : ℕ) (σ : ℕ → ℝ)
    (J : ∀ n, SpinSubset n d → Ω n → ℝ)
    (hIndep : ∀ n, iIndepFun (J n) (P n))
    (hLaw : ∀ n (S : SpinSubset n d),
      HasLaw (J n S) (gaussianReal 0 (Real.toNNReal ((σ S.1.card) ^ 2))) (P n))
    (β γ : ℝ) :
    Tendsto (fun n : ℕ ↦
      variance (fun ω ↦ qaoaRealExpect
        (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J n S ω)) β γ)
        (scaledHamiltonian n d (fun S ↦ J n S ω))) (P n))
      atTop (𝓝 0) := by
  have htot : Tendsto (fun n : ℕ ↦
      (∫ ω, qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J n S ω)) β γ)
          ((scaledHamiltonian n d (fun S ↦ J n S ω)) ^ 2) ∂(P n)) -
      (∫ ω, qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J n S ω)) β γ)
          (scaledHamiltonian n d (fun S ↦ J n S ω)) ∂(P n)) ^ 2) atTop (𝓝 0) := by
    have h1 := tendsto_expected_mth_moment_of_hasLaw P d σ J hIndep hLaw β γ 1
    have h2 := tendsto_expected_mth_moment_of_hasLaw P d σ J hIndep hLaw β γ 2
    simp only [pow_one] at h1
    simpa only [sub_self] using h2.sub (h1.pow 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htot ?_ ?_
  · intro n
    exact ProbabilityTheory.variance_nonneg _ (P n)
  · intro n
    have hdec := total_variance_decomposition σ (hLaw n) β γ
    have hq := expected_quantum_variance_nonneg (P := P n) (J n) β γ
    linarith

/-- **`L^2` Instance Independence (general probability spaces)**:
`lim_{n → ∞} 𝔼[(⟨H/n⟩ - limitingEnergy d σ β γ)^2] = 0`. -/
theorem tendsto_L2_expected_energy_of_hasLaw
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (d : ℕ) (σ : ℕ → ℝ)
    (J : ∀ n, SpinSubset n d → Ω n → ℝ)
    (hIndep : ∀ n, iIndepFun (J n) (P n))
    (hLaw : ∀ n (S : SpinSubset n d),
      HasLaw (J n S) (gaussianReal 0 (Real.toNNReal ((σ S.1.card) ^ 2))) (P n))
    (β γ : ℝ) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, (qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J n S ω)) β γ)
          (scaledHamiltonian n d (fun S ↦ J n S ω)) - limitingEnergy d σ β γ) ^ 2 ∂(P n))
      atTop (𝓝 0) := by
  set L := limitingEnergy d σ β γ
  have hid : ∀ n : ℕ,
      (∫ ω, (qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J n S ω)) β γ)
          (scaledHamiltonian n d (fun S ↦ J n S ω)) - L) ^ 2 ∂(P n)) =
        variance (fun ω ↦ qaoaRealExpect
          (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J n S ω)) β γ)
          (scaledHamiltonian n d (fun S ↦ J n S ω))) (P n) +
        ((∫ ω, qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J n S ω)) β γ)
          (scaledHamiltonian n d (fun S ↦ J n S ω)) ∂(P n)) - L) ^ 2 := by
    intro n
    let X : Ω n → ℝ := fun ω ↦
      qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J n S ω)) β γ)
        (scaledHamiltonian n d (fun S ↦ J n S ω))
    have hX2 : MemLp X 2 (P n) := by
      simpa only [X, pow_one, ENNReal.coe_ofNat] using
        memLp_qaoaRealExpect_pow_of_hasLaw σ (hLaw n) β γ 1 2
    have hX1 : Integrable X (P n) := hX2.integrable one_le_two
    have hXsq : Integrable (fun ω ↦ (X ω) ^ 2) (P n) := hX2.integrable_sq
    have hvar : variance X (P n) = (∫ ω, (X ω) ^ 2 ∂(P n)) - (∫ ω, X ω ∂(P n)) ^ 2 :=
      ProbabilityTheory.variance_eq_sub hX2
    have h12 : Integrable (fun ω ↦ (X ω) ^ 2 - (2 * L) * X ω) (P n) :=
      hXsq.sub (hX1.const_mul (2 * L))
    have hexp : (fun ω ↦ (X ω - L) ^ 2) = fun ω ↦ ((X ω) ^ 2 - (2 * L) * X ω) + L ^ 2 := by
      ext ω; ring
    change ∫ ω, (X ω - L) ^ 2 ∂(P n) = variance X (P n) + ((∫ ω, X ω ∂(P n)) - L) ^ 2
    rw [hexp, integral_add h12 (integrable_const (L ^ 2)),
      integral_sub hXsq (hX1.const_mul (2 * L)), integral_const_mul, integral_const,
      probReal_univ, one_smul, hvar]
    ring
  simp_rw [hid]
  have hv := tendsto_variance_expected_energy_zero_of_hasLaw P d σ J hIndep hLaw β γ
  have hm := tendsto_expected_mth_moment_of_hasLaw P d σ J hIndep hLaw β γ 1
  simp only [pow_one] at hm
  have hbias : Tendsto (fun n : ℕ ↦
      ((∫ ω, qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J n S ω)) β γ)
        (scaledHamiltonian n d (fun S ↦ J n S ω)) ∂(P n)) - L) ^ 2) atTop (𝓝 0) := by
    simpa only [L, sub_self, zero_pow (by decide : 2 ≠ 0)] using
      (hm.sub (tendsto_const_nhds (x := L))).pow 2
  simpa using hv.add hbias

/-- **Instance Independence in Probability (general probability spaces)**: For every `ε > 0`,
`P_n {ω | ε ≤ |⟨H(ω)/n⟩ - limitingEnergy d σ β γ|} → 0` as `n → ∞`. -/
theorem tendsto_prob_expected_energy_of_hasLaw
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (d : ℕ) (σ : ℕ → ℝ)
    (J : ∀ n, SpinSubset n d → Ω n → ℝ)
    (hIndep : ∀ n, iIndepFun (J n) (P n))
    (hLaw : ∀ n (S : SpinSubset n d),
      HasLaw (J n S) (gaussianReal 0 (Real.toNNReal ((σ S.1.card) ^ 2))) (P n))
    (β γ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      P n {ω | ε ≤ |qaoaRealExpect
        (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J n S ω)) β γ)
        (scaledHamiltonian n d (fun S ↦ J n S ω)) - limitingEnergy d σ β γ|})
      atTop (𝓝 0) := by
  set L := limitingEnergy d σ β γ
  have hmean := tendsto_expected_mth_moment_of_hasLaw P d σ J hIndep hLaw β γ 1
  simp only [pow_one] at hmean
  have hbias_ev : ∀ᶠ n : ℕ in atTop,
      |(∫ ω, qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J n S ω)) β γ)
        (scaledHamiltonian n d (fun S ↦ J n S ω)) ∂(P n)) - L| ≤ ε / 2 := by
    have hball : Metric.ball L (ε / 2) ∈ 𝓝 L := Metric.ball_mem_nhds L (half_pos hε)
    filter_upwards [hmean.eventually hball] with n hn
    exact le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hn)
  have hupper : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (variance (fun ω ↦ qaoaRealExpect
        (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J n S ω)) β γ)
        (scaledHamiltonian n d (fun S ↦ J n S ω))) (P n) / (ε / 2) ^ 2))
      atTop (𝓝 0) := by
    have hv := tendsto_variance_expected_energy_zero_of_hasLaw P d σ J hIndep hLaw β γ
    have hdiv : Tendsto (fun n : ℕ ↦
        variance (fun ω ↦ qaoaRealExpect
          (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J n S ω)) β γ)
          (scaledHamiltonian n d (fun S ↦ J n S ω))) (P n) / (ε / 2) ^ 2) atTop (𝓝 0) := by
      simpa using hv.div_const ((ε / 2) ^ 2)
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hbias_ev] with n hbn
  let X : Ω n → ℝ := fun ω ↦
    qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J n S ω)) β γ)
      (scaledHamiltonian n d (fun S ↦ J n S ω))
  have hX2 : MemLp X 2 (P n) := by
    simpa only [X, pow_one, ENNReal.coe_ofNat] using
      memLp_qaoaRealExpect_pow_of_hasLaw σ (hLaw n) β γ 1 2
  have hsub : {ω | ε ≤ |X ω - L|} ⊆ {ω | ε / 2 ≤ |X ω - (∫ ω', X ω' ∂(P n))|} := by
    intro ω hω
    change |(∫ ω', X ω' ∂(P n)) - L| ≤ ε / 2 at hbn
    have htri : |X ω - L| ≤ |X ω - (∫ ω', X ω' ∂(P n))| + |(∫ ω', X ω' ∂(P n)) - L| := by
      have : X ω - L = (X ω - (∫ ω', X ω' ∂(P n))) + ((∫ ω', X ω' ∂(P n)) - L) := by ring
      rw [this]
      exact abs_add_le _ _
    change ε / 2 ≤ |X ω - (∫ ω', X ω' ∂(P n))|
    linarith [show ε ≤ |X ω - L| from hω]
  exact (measure_mono hsub).trans (ProbabilityTheory.meas_ge_le_variance_div_sq hX2 (half_pos hε))

/-! ### Canonical `couplingMeasure` corollaries -/

private lemma iIndepFun_couplingMeasure (n d : ℕ) (σ : ℕ → ℝ) :
    iIndepFun (fun S (J : SpinSubset n d → ℝ) ↦ J S) (couplingMeasure n d σ) := by
  rw [couplingMeasure_eq_pi]
  exact ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)

private lemma hasLaw_couplingMeasure (n d : ℕ) (σ : ℕ → ℝ) (S : SpinSubset n d) :
    HasLaw (fun J : SpinSubset n d → ℝ ↦ J S)
      (gaussianReal 0 (Real.toNNReal ((σ S.1.card) ^ 2))) (couplingMeasure n d σ) := by
  rw [couplingMeasure_eq_pi]
  exact (MeasureTheory.measurePreserving_eval
    (fun S : SpinSubset n d ↦ gaussianReal 0 (Real.toNNReal ((σ S.1.card) ^ 2))) S).hasLaw

/-- **Concentration of Measure (Section 3.1, line 143)**: Under `couplingMeasure n d σ`, the
average quantum variance `𝔼_J[⟨(H/n)^2⟩ - ⟨H/n⟩^2]` vanishes as `n → ∞`. -/
theorem tendsto_expected_quantum_variance_zero (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ) :
    Tendsto (fun n : ℕ ↦
      ∫ J, (qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d J) β γ)
          ((scaledHamiltonian n d J) ^ 2) -
        (qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d J) β γ)
          (scaledHamiltonian n d J)) ^ 2) ∂(couplingMeasure n d σ))
      atTop (𝓝 0) :=
  tendsto_expected_quantum_variance_zero_of_hasLaw (fun n ↦ couplingMeasure n d σ) d σ
    (fun _ S J ↦ J S) (fun n ↦ iIndepFun_couplingMeasure n d σ)
    (fun n S ↦ hasLaw_couplingMeasure n d σ S) β γ

/-- **Instance Independence (Section 3.1, line 144)**: Under `couplingMeasure n d σ`, the
disorder variance `Var_J[⟨H/n⟩]` vanishes as `n → ∞`. -/
theorem tendsto_variance_expected_energy_zero (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ) :
    Tendsto (fun n : ℕ ↦
      variance (fun J ↦ qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d J) β γ)
        (scaledHamiltonian n d J)) (couplingMeasure n d σ))
      atTop (𝓝 0) :=
  tendsto_variance_expected_energy_zero_of_hasLaw (fun n ↦ couplingMeasure n d σ) d σ
    (fun _ S J ↦ J S) (fun n ↦ iIndepFun_couplingMeasure n d σ)
    (fun n S ↦ hasLaw_couplingMeasure n d σ S) β γ

/-- **`L^2` Instance Independence**: Under `couplingMeasure n d σ`,
`𝔼_J[(⟨H/n⟩ - limitingEnergy d σ β γ)^2] → 0` as `n → ∞`. -/
theorem tendsto_L2_expected_energy (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ) :
    Tendsto (fun n : ℕ ↦
      ∫ J, (qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d J) β γ)
          (scaledHamiltonian n d J) - limitingEnergy d σ β γ) ^ 2 ∂(couplingMeasure n d σ))
      atTop (𝓝 0) :=
  tendsto_L2_expected_energy_of_hasLaw (fun n ↦ couplingMeasure n d σ) d σ
    (fun _ S J ↦ J S) (fun n ↦ iIndepFun_couplingMeasure n d σ)
    (fun n S ↦ hasLaw_couplingMeasure n d σ S) β γ

/-- **Instance Independence in Probability**: Under `couplingMeasure n d σ`, for every `ε > 0`,
`P_n {J | ε ≤ |⟨H(J)/n⟩ - limitingEnergy d σ β γ|} → 0` as `n → ∞`. -/
theorem tendsto_prob_expected_energy (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      couplingMeasure n d σ {J | ε ≤ |qaoaRealExpect
        (qaoaState n (mixedSpinHamiltonian n d J) β γ)
        (scaledHamiltonian n d J) - limitingEnergy d σ β γ|})
      atTop (𝓝 0) :=
  tendsto_prob_expected_energy_of_hasLaw (fun n ↦ couplingMeasure n d σ) d σ
    (fun _ S J ↦ J S) (fun n ↦ iIndepFun_couplingMeasure n d σ)
    (fun n S ↦ hasLaw_couplingMeasure n d σ S) β γ hε

end Papers.arxiv_2102_12043
