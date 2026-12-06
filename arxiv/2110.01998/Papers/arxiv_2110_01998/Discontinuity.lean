module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Modulus of continuity for superlacunar trigonometric series and continuity of Gaussian
   stationary random processes", arXiv:2110.01998, https://arxiv.org/abs/2110.01998. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_01998.Basic
public import Papers.arxiv_2110_01998.GaussianSpace
public import Papers.arxiv_2110_01998.PhaseAlignment

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Probability.Independence.InfinitePi

/-!
# Extreme Discontinuity of the Superlacunar Gaussian Process for $1/2 < \Delta \le 1$

This module formalizes the Belyaev-type almost-sure extreme discontinuity (unboundedness on every
nonempty open interval and nowhere continuity of sample paths) of the superlacunar stationary
Gaussian process $\nu_\Delta$ and its real realization in the regime $1/2 < \Delta \le 1$, from
Section 3 of Formica, Ostrovsky, and Sirota (`arXiv:2110.01998`).

## Main declarations

* `Papers.arxiv_2110_01998.superlacunarNuFreq`: the signed superlacunar integer frequency
  sequence $\mathrm{sign}(k) \cdot 2^{2^{|k|}}$ (`0` at $k = 0$).
* `Papers.arxiv_2110_01998.nuPartialSum`, `Papers.arxiv_2110_01998.nuProcess`: partial sums
  and sample paths of $\nu_\Delta(t) = \lim_{N \to \infty} \sum_{0 < |k| \le N} |k|^{-\Delta}
  \kappa_k \exp(i t\,\mathrm{sign}(k) 2^{2^{|k|}})$.
* `Papers.arxiv_2110_01998.realNuPartialSum`, `Papers.arxiv_2110_01998.realNuProcess`:
  partial sums and sample paths of the real stationary Gaussian process with the same covariance.
* `Papers.arxiv_2110_01998.ae_exists_tendsto_nuProcess_of_rat`: simultaneous almost-sure
  convergence at all rationals $q \in \mathbb{Q}$ for $\Delta > 1/2$.
* `Papers.arxiv_2110_01998.measure_exists_rat_nuProcess_re_gt_ge_half`,
  `Papers.arxiv_2110_01998.measure_exists_rat_nuProcess_re_lt_ge_half`: probability lower
  bound $\ge 1/2$ for exceeding arbitrary thresholds on rationals in $(a, b)$.
* `Papers.arxiv_2110_01998.ae_forall_rat_interval_unbounded_nuProcess`,
  `Papers.arxiv_2110_01998.ae_not_continuousOn_nuProcess`,
  `Papers.arxiv_2110_01998.ae_forall_not_continuousAt_nuProcess`: almost-sure unboundedness on
  every nonempty open interval and nowhere continuity of $\nu_\Delta$ for $1/2 < \Delta \le 1$.
* `Papers.arxiv_2110_01998.ae_forall_rat_interval_unbounded_realNuProcess`,
  `Papers.arxiv_2110_01998.ae_not_continuousOn_realNuProcess`,
  `Papers.arxiv_2110_01998.ae_forall_not_continuousAt_realNuProcess`: corresponding almost-sure
  unboundedness and nowhere continuity for `realNuProcess`.

## Source correspondence

- `main.tex`, Section 3 (around `(key rand process)` and the
  Belyaev discontinuity statement for $\Delta \le 1$).
-/

public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal Topology Real Complex

namespace Papers.arxiv_2110_01998

section NuDefinitions

/-- Signed superlacunar frequency sequence $n_\nu(k) = \mathrm{sign}(k) \cdot 2^{2^{|k|}}$ for
$k \ne 0$, and $n_\nu(0) = 0$. -/
@[expose] def superlacunarNuFreq (k : ℤ) : ℤ :=
  if 1 ≤ k then (2 : ℤ) ^ (2 ^ k.toNat)
  else if k ≤ -1 then -((2 : ℤ) ^ (2 ^ (-k).toNat))
  else 0

/-- Definitional expansion for `superlacunarNuFreq`. -/
lemma superlacunarNuFreq_def (k : ℤ) :
    superlacunarNuFreq k =
      if 1 ≤ k then (2 : ℤ) ^ (2 ^ k.toNat)
      else if k ≤ -1 then -((2 : ℤ) ^ (2 ^ (-k).toNat))
      else 0 := rfl

@[simp] lemma superlacunarNuFreq_zero : superlacunarNuFreq 0 = 0 := by
  simp [superlacunarNuFreq]

/-- Value of `superlacunarNuFreq` on positive indices `k ≥ 1`. -/
lemma superlacunarNuFreq_of_one_le {k : ℤ} (hk : 1 ≤ k) :
    superlacunarNuFreq k = (2 : ℤ) ^ (2 ^ k.toNat) := by
  simp [superlacunarNuFreq, hk]

/-- Value of `superlacunarNuFreq` on negative indices `k ≤ -1`. -/
lemma superlacunarNuFreq_of_le_neg_one {k : ℤ} (hk : k ≤ -1) :
    superlacunarNuFreq k = -((2 : ℤ) ^ (2 ^ (-k).toNat)) := by
  have hnot : ¬ (1 : ℤ) ≤ k := by omega
  simp [superlacunarNuFreq, hnot, hk]

@[simp] lemma superlacunarNuFreq_nat {k : ℕ} (hk : 1 ≤ k) :
    superlacunarNuFreq (k : ℤ) = (superlacunarNatFreq k : ℤ) := by
  have hk1 : (1 : ℤ) ≤ (k : ℤ) := Int.ofNat_le.mpr hk
  rw [superlacunarNuFreq_of_one_le hk1, Int.toNat_natCast, superlacunarNatFreq_def]
  push_cast
  rfl

@[simp] lemma superlacunarNuFreq_neg (k : ℤ) :
    superlacunarNuFreq (-k) = -superlacunarNuFreq k := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have h1 : (1 : ℤ) ≤ -k := by omega
    have h2 : k ≤ -1 := by omega
    rw [superlacunarNuFreq_of_one_le h1, superlacunarNuFreq_of_le_neg_one h2]
    simp
  · simp
  · have h1 : (1 : ℤ) ≤ k := by omega
    have h2 : -k ≤ -1 := by omega
    rw [superlacunarNuFreq_of_le_neg_one h2, superlacunarNuFreq_of_one_le h1]
    simp

/-- `superlacunarNuFreq` is a strict frequency sequence. -/
theorem isStrictFreqSeq_superlacunarNuFreq : IsStrictFreqSeq superlacunarNuFreq := by
  refine ⟨by norm_num [superlacunarNuFreq], by norm_num [superlacunarNuFreq], ?_, ?_⟩
  · intro k hk
    have hk1 : (1 : ℤ) ≤ k + 1 := by omega
    rw [superlacunarNuFreq_of_one_le hk, superlacunarNuFreq_of_one_le hk1]
    have hto : (k + 1).toNat = k.toNat + 1 := by omega
    rw [hto, pow_succ, pow_mul, sq]
    have hpos : (2 : ℤ) ≤ (2 : ℤ) ^ (2 ^ k.toNat) :=
      le_self_pow₀ (by norm_num) (by positivity)
    nlinarith
  · intro k hk
    have hk1 : k ≤ -1 := by omega
    have hk2 : k - 1 ≤ -1 := by omega
    rw [superlacunarNuFreq_of_le_neg_one hk1, superlacunarNuFreq_of_le_neg_one hk2]
    have hto : (-(k - 1)).toNat = (-k).toNat + 1 := by omega
    rw [hto, pow_succ, pow_mul, sq]
    have hpos : (2 : ℤ) ≤ (2 : ℤ) ^ (2 ^ (-k).toNat) :=
      le_self_pow₀ (by norm_num) (by positivity)
    nlinarith

/-- `superlacunarNuFreq` is superlacunar. -/
theorem isSuperlacunarFreqSeq_superlacunarNuFreq :
    IsSuperlacunarFreqSeq superlacunarNuFreq := by
  have hlim : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (2 ^ (k + 1))) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_atTop_mono (fun k ↦ (Nat.lt_pow_self (by norm_num : 1 < 2)).le)
        (tendsto_add_atTop_nat 1))
  refine ⟨isStrictFreqSeq_superlacunarNuFreq.isAdmFreqSeq, ?_, ?_⟩
  · have h_eq : (fun k : ℕ ↦ (superlacunarNuFreq ((k : ℤ) + 2) : ℝ) /
        (superlacunarNuFreq ((k : ℤ) + 1) : ℝ)) = fun k : ℕ ↦ (2 : ℝ) ^ (2 ^ (k + 1)) := by
      ext k
      rw [superlacunarNuFreq_of_one_le (by omega), superlacunarNuFreq_of_one_le (by omega),
        show ((k : ℤ) + 1).toNat = k + 1 by omega,
        show ((k : ℤ) + 2).toNat = k + 2 by omega, pow_succ (2 : ℕ) (k + 1), mul_two, pow_add]
      push_cast; have hne : (2 : ℝ) ^ (2 ^ (k + 1)) ≠ 0 := by positivity
      field_simp [hne]
    rwa [h_eq]
  · have h_eq : (fun k : ℕ ↦ |(superlacunarNuFreq (-(k + 2 : ℤ)) : ℝ)| /
        |(superlacunarNuFreq (-(k + 1 : ℤ)) : ℝ)|) = fun k : ℕ ↦ (2 : ℝ) ^ (2 ^ (k + 1)) := by
      ext k
      rw [superlacunarNuFreq_of_le_neg_one (by omega),
        superlacunarNuFreq_of_le_neg_one (by omega),
        show (-(-(k + 1 : ℤ))).toNat = k + 1 by omega,
        show (-(-(k + 2 : ℤ))).toNat = k + 2 by omega]
      push_cast
      rw [abs_neg, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
        pow_succ (2 : ℕ) (k + 1), mul_two, pow_add]
      have hne : (2 : ℝ) ^ (2 ^ (k + 1)) ≠ 0 := by positivity
      field_simp [hne]
    rwa [h_eq]

/-- Symmetric partial sums of the complex superlacunar Gaussian process $\nu_\Delta$. -/
@[expose] noncomputable def nuPartialSum (Δ : ℝ) (t : ℝ) (N : ℕ) (ω : GaussOmega) : ℂ :=
  ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
    ((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * (kappaInt k ω : ℂ) *
      Complex.exp (Complex.I * t * superlacunarNuFreq k)

/-- Unfolding lemma for `nuPartialSum`. -/
lemma nuPartialSum_def (Δ : ℝ) (t : ℝ) (N : ℕ) (ω : GaussOmega) :
    nuPartialSum Δ t N ω =
      ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
        ((|(k : ℝ)| ^ (-Δ) : ℝ) : ℂ) * (kappaInt k ω : ℂ) *
          Complex.exp (Complex.I * t * superlacunarNuFreq k) := rfl

/-- Complex superlacunar stationary Gaussian process $\nu_\Delta(t)$ on `GaussOmega`. -/
@[expose] noncomputable def nuProcess (Δ : ℝ) (t : ℝ) (ω : GaussOmega) : ℂ :=
  gaussProcess superlacunarNuFreq Δ t ω

/-- Unfolding lemma for `nuProcess`. -/
lemma nuProcess_def (Δ : ℝ) (t : ℝ) (ω : GaussOmega) :
    nuProcess Δ t ω = gaussProcess superlacunarNuFreq Δ t ω := rfl

/-- Expresses `nuProcess Δ t ω` as the `limUnder` of `nuPartialSum Δ t N ω`. -/
lemma nuProcess_eq_limUnder (Δ : ℝ) (t : ℝ) (ω : GaussOmega) :
    nuProcess Δ t ω = limUnder atTop (fun N : ℕ ↦ nuPartialSum Δ t N ω) := rfl

/-- Partial sums of the real superlacunar stationary Gaussian process. -/
@[expose] noncomputable def realNuPartialSum (Δ : ℝ) (t : ℝ) (N : ℕ) (ω : GaussOmega) : ℝ :=
  Real.sqrt 2 * ∑ k ∈ Finset.Icc 1 N,
    (k : ℝ) ^ (-Δ) *
      (kappaInt (k : ℤ) ω * Real.cos (superlacunarNuFreq (k : ℤ) * t) +
       kappaInt (-(k : ℤ)) ω * Real.sin (superlacunarNuFreq (k : ℤ) * t))

/-- Unfolding lemma for `realNuPartialSum`. -/
lemma realNuPartialSum_def (Δ : ℝ) (t : ℝ) (N : ℕ) (ω : GaussOmega) :
    realNuPartialSum Δ t N ω =
      Real.sqrt 2 * ∑ k ∈ Finset.Icc 1 N,
        (k : ℝ) ^ (-Δ) *
          (kappaInt (k : ℤ) ω * Real.cos (superlacunarNuFreq (k : ℤ) * t) +
           kappaInt (-(k : ℤ)) ω * Real.sin (superlacunarNuFreq (k : ℤ) * t)) := rfl

/-- Real-valued superlacunar stationary Gaussian process on `GaussOmega`. -/
@[expose] noncomputable def realNuProcess (Δ : ℝ) (t : ℝ) (ω : GaussOmega) : ℝ :=
  realGaussProcess superlacunarNuFreq Δ t ω

/-- Unfolding lemma for `realNuProcess`. -/
lemma realNuProcess_def (Δ : ℝ) (t : ℝ) (ω : GaussOmega) :
    realNuProcess Δ t ω = realGaussProcess superlacunarNuFreq Δ t ω := rfl

private lemma coe_toPNat'_of_pos {k : ℕ} (hk : 0 < k) : (k.toPNat' : ℕ) = k := by
  simp [Nat.toPNat'_coe, hk]

private lemma sum_Icc_neg_erase_zero {α : Type*} [AddCommMonoid α] (F : ℤ → α) (N : ℕ) :
    ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0, F k =
      ∑ k ∈ Finset.Icc 1 N, (F (k : ℤ) + F (-(k : ℤ))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h_pos_not : ((N + 1 : ℕ) : ℤ) ∉ (Finset.Icc (-(N : ℤ)) N).erase 0 := by
      simp only [Finset.mem_erase, Finset.mem_Icc, ne_eq, not_and]; omega
    have h_neg_not : -((N + 1 : ℕ) : ℤ) ∉
        insert ((N + 1 : ℕ) : ℤ) ((Finset.Icc (-(N : ℤ)) N).erase 0) := by
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc, ne_eq, not_or]; omega
    have h_eq : (Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ)).erase 0 =
        insert (-((N + 1 : ℕ) : ℤ))
          (insert ((N + 1 : ℕ) : ℤ) ((Finset.Icc (-(N : ℤ)) N).erase 0)) := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert, Nat.cast_succ]
      omega
    rw [h_eq, Finset.sum_insert h_neg_not, Finset.sum_insert h_pos_not, ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    abel

private lemma kappaInt_nat_eq_posNz {k : ℕ} (hk : 0 < k) (ω : GaussOmega) :
    kappaInt (k : ℤ) ω = kappa (posNz k.toPNat') ω := by
  have hkn : (k.toPNat' : ℕ) = k := coe_toPNat'_of_pos hk
  have : (k : ℤ) = ((posNz k.toPNat' : NzInt) : ℤ) := by simp [hkn]
  rw [this, kappaInt_coe]

private lemma kappaInt_neg_nat_eq_negNz {k : ℕ} (hk : 0 < k) (ω : GaussOmega) :
    kappaInt (-(k : ℤ)) ω = kappa (negNz k.toPNat') ω := by
  have hkn : (k.toPNat' : ℕ) = k := coe_toPNat'_of_pos hk
  have : -(k : ℤ) = ((negNz k.toPNat' : NzInt) : ℤ) := by simp [hkn]
  rw [this, kappaInt_coe]

private lemma kappa_pos_add_neg_eq_sqrt_two_mul_symGauss (k : ℕ+) (ω : GaussOmega) :
    kappa (posNz k) ω + kappa (negNz k) ω = Real.sqrt 2 * symGauss k ω := by
  have hsq : Real.sqrt 2 ≠ 0 := by positivity
  change kappa (posNz k) ω + kappa (negNz k) ω =
    Real.sqrt 2 * ((kappa (posNz k) ω + kappa (negNz k) ω) / Real.sqrt 2)
  field_simp [hsq]

/-- Real part of the $N$-th partial sum `nuPartialSum Δ t N ω` expressed in terms of the paired
symmetric Gaussian sequence `symGauss`. -/
theorem nuPartialSum_re (Δ t : ℝ) (N : ℕ) (ω : GaussOmega) :
    (nuPartialSum Δ t N ω).re =
      Real.sqrt 2 * ∑ k ∈ Finset.Icc 1 N,
        (k : ℝ) ^ (-Δ) * symGauss k.toPNat' ω *
          Real.cos (superlacunarFreqReal k * t) := by
  rw [nuPartialSum_def, Complex.re_sum, sum_Icc_neg_erase_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_pos : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
  have hkn : (k.toPNat' : ℕ) = k := coe_toPNat'_of_pos hk_pos
  have habs1 : |((k : ℤ) : ℝ)| = (k : ℝ) := by simp
  have habs2 : |((-(k : ℤ) : ℤ) : ℝ)| = (k : ℝ) := by simp
  have hre_exp (u : ℝ) : (Complex.exp (Complex.I * (u : ℂ))).re = Real.cos u := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.add_re, Complex.mul_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre_term (r : ℝ) (z : ℤ) :
      ((((|(z : ℝ)| ^ (-Δ) : ℝ) : ℂ) * (r : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (superlacunarNuFreq z : ℂ)))).re =
        |(z : ℝ)| ^ (-Δ) * r * Real.cos (t * (superlacunarNuFreq z : ℝ)) := by
    rw [← Complex.ofReal_mul, show Complex.I * (t : ℂ) * (superlacunarNuFreq z : ℂ) =
      Complex.I * ((t * (superlacunarNuFreq z : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul, hre_exp]
  rw [hre_term, hre_term, habs1, habs2, superlacunarNuFreq_neg, Int.cast_neg,
    show t * -(superlacunarNuFreq (k : ℤ) : ℝ) = -(t * (superlacunarNuFreq (k : ℤ) : ℝ)) by ring,
    Real.cos_neg, kappaInt_nat_eq_posNz hk_pos, kappaInt_neg_nat_eq_negNz hk_pos]
  have hfreq : (superlacunarNuFreq (k : ℤ) : ℝ) = superlacunarFreqReal k := by
    rw [superlacunarNuFreq_nat hk_pos, superlacunarFreqReal_eq_natCast]
    rfl
  rw [hfreq, show t * superlacunarFreqReal k = superlacunarFreqReal k * t by ring]
  calc (k : ℝ) ^ (-Δ) * kappa (posNz k.toPNat') ω * Real.cos (superlacunarFreqReal k * t) +
        (k : ℝ) ^ (-Δ) * kappa (negNz k.toPNat') ω * Real.cos (superlacunarFreqReal k * t)
      = (k : ℝ) ^ (-Δ) * (kappa (posNz k.toPNat') ω + kappa (negNz k.toPNat') ω) *
          Real.cos (superlacunarFreqReal k * t) := by ring
    _ = (k : ℝ) ^ (-Δ) * (Real.sqrt 2 * symGauss k.toPNat' ω) *
          Real.cos (superlacunarFreqReal k * t) := by
        rw [kappa_pos_add_neg_eq_sqrt_two_mul_symGauss]
    _ = Real.sqrt 2 * ((k : ℝ) ^ (-Δ) * symGauss k.toPNat' ω *
          Real.cos (superlacunarFreqReal k * t)) := by ring

end NuDefinitions

section MeasurabilityAndConvergence

@[fun_prop]
private lemma measurable_kappaInt (k : ℤ) : Measurable (kappaInt k) := by
  by_cases hk : k = 0
  · subst hk
    rw [show kappaInt 0 = fun _ ↦ 0 from funext kappaInt_zero]
    fun_prop
  · have h_eq : kappaInt k = kappa ⟨k, hk⟩ := funext (kappaInt_of_ne_zero hk)
    rw [h_eq]; exact measurable_kappa ⟨k, hk⟩

/-- For every $\Delta, t \in \mathbb{R}$, `nuProcess Δ t` is measurable on `GaussOmega`. -/
@[fun_prop]
theorem measurable_nuProcess (Δ t : ℝ) : Measurable (nuProcess Δ t) := by
  have hsm : ∀ N : ℕ, StronglyMeasurable (nuPartialSum Δ t N) := fun N ↦ by
    refine Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ ?_
    exact (Measurable.stronglyMeasurable (by fun_prop))
  exact (StronglyMeasurable.limUnder hsm).measurable

/-- For every $\Delta, t \in \mathbb{R}$, `realNuProcess Δ t` is measurable on `GaussOmega`. -/
@[fun_prop]
theorem measurable_realNuProcess (Δ t : ℝ) : Measurable (realNuProcess Δ t) := by
  have hsm : ∀ N : ℕ, StronglyMeasurable (fun ω ↦ ∑ k ∈ Finset.Icc 1 N,
      (k : ℝ) ^ (-Δ) *
        (kappaInt (k : ℤ) ω * Real.cos (superlacunarNuFreq (k : ℤ) * t) +
         kappaInt (-(k : ℤ)) ω * Real.sin (superlacunarNuFreq (k : ℤ) * t))) := fun N ↦ by
    refine Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ ?_
    exact (Measurable.stronglyMeasurable (by fun_prop))
  have hm : Measurable (fun ω ↦ limUnder atTop (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
      (k : ℝ) ^ (-Δ) *
        (kappaInt (k : ℤ) ω * Real.cos (superlacunarNuFreq (k : ℤ) * t) +
         kappaInt (-(k : ℤ)) ω * Real.sin (superlacunarNuFreq (k : ℤ) * t)))) :=
    (StronglyMeasurable.limUnder hsm).measurable
  change Measurable (fun ω ↦ Real.sqrt 2 * limUnder atTop _)
  exact measurable_const.mul hm

/-- For $\Delta > 1/2$, the partial sums of $\nu_\Delta(q)$ converge almost surely to
$\nu_\Delta(q)$ simultaneously for all rationals $q \in \mathbb{Q}$. -/
theorem ae_tendsto_nuProcess_of_rat {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    ∀ᵐ ω ∂gaussMeasure, ∀ q : ℚ,
      Tendsto (fun N : ℕ ↦ nuPartialSum Δ (q : ℝ) N ω) atTop
        (𝓝 (nuProcess Δ (q : ℝ) ω)) :=
  ae_all_iff.mpr fun q ↦ ae_tendsto_gaussProcess superlacunarNuFreq hΔ (q : ℝ)

/-- For $\Delta > 1/2$, the partial sums of $\nu_\Delta(q)$ converge almost surely simultaneously
for all rationals $q \in \mathbb{Q}$. -/
theorem ae_exists_tendsto_nuProcess_of_rat {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    ∀ᵐ ω ∂gaussMeasure, ∀ q : ℚ,
      ∃ S : ℂ, Tendsto (fun N : ℕ ↦ nuPartialSum Δ (q : ℝ) N ω) atTop (𝓝 S) :=
  (ae_tendsto_nuProcess_of_rat hΔ).mono fun ω hω q ↦ ⟨nuProcess Δ (q : ℝ) ω, hω q⟩

/-- For $\Delta > 1/2$, the partial sums of `realNuProcess Δ q` converge almost surely to
`realNuProcess Δ q` simultaneously for all rationals $q \in \mathbb{Q}$. -/
theorem ae_tendsto_realNuProcess_of_rat {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    ∀ᵐ ω ∂gaussMeasure, ∀ q : ℚ,
      Tendsto (fun N : ℕ ↦ realNuPartialSum Δ (q : ℝ) N ω) atTop
        (𝓝 (realNuProcess Δ (q : ℝ) ω)) :=
  ae_all_iff.mpr fun q ↦ ae_tendsto_realGaussProcess superlacunarNuFreq hΔ (q : ℝ)

end MeasurabilityAndConvergence

section SharedCores

private noncomputable def nuCosCoeff (Δ : ℝ) (q : ℚ) (k : ℕ+) : ℝ :=
  (k : ℝ) ^ (-Δ) * Real.cos (superlacunarFreqReal k * (q : ℝ))

private lemma summable_nuCosCoeff_sq {Δ : ℝ} (hΔ : 1 / 2 < Δ) (q : ℚ) :
    Summable (fun k : ℕ+ ↦ nuCosCoeff Δ q k ^ 2) := by
  have hnat : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-2 * Δ)) := by
    rw [Real.summable_nat_rpow]; linarith
  have hpnat : Summable (fun k : ℕ+ ↦ (k : ℝ) ^ (-2 * Δ)) :=
    hnat.subtype (fun n : ℕ ↦ 0 < n)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hpnat
  have hcos2 : Real.cos (superlacunarFreqReal k * (q : ℝ)) ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one _) 2
  have hsq : ((k : ℝ) ^ (-Δ)) ^ 2 = (k : ℝ) ^ (-2 * Δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
  calc nuCosCoeff Δ q k ^ 2
      = ((k : ℝ) ^ (-Δ)) ^ 2 * Real.cos (superlacunarFreqReal k * (q : ℝ)) ^ 2 := by
        simp only [nuCosCoeff]; ring
    _ ≤ ((k : ℝ) ^ (-Δ)) ^ 2 * 1 := mul_le_mul_of_nonneg_left hcos2 (sq_nonneg _)
    _ = (k : ℝ) ^ (-2 * Δ) := by rw [mul_one, hsq]

private lemma measure_exists_rat_gt_ge_half_core (Δ : ℝ)
    {a b : ℝ} (hab : a < b) (M : ℝ)
    (Y : ℚ → GaussOmega → ℝ)
    (Z : ℕ+ → GaussOmega → ℝ) (hmZ : ∀ k : ℕ+, Measurable (Z k))
    (R : ℚ → ℕ → GaussOmega → ℝ) (hmR : ∀ q : ℚ, ∀ N : ℕ, Measurable (R q N))
    (Ωconv : Set GaussOmega) (hconv_ae : ∀ᵐ ω ∂gaussMeasure, ω ∈ Ωconv)
    (hdecomp : ∀ ω ∈ Ωconv, ∀ q : ℚ, ∀ N : ℕ,
      Y q ω = Real.sqrt 2 *
        (∑ k ∈ Finset.Icc 1 N, nuCosCoeff Δ q k.toPNat' * Z k.toPNat' ω + R q N ω))
    (hdivZ : ∀ k₀ : ℕ+, ∀ᵐ ω ∂gaussMeasure,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (k₀ : ℕ) N, (k : ℝ) ^ (-Δ) * |Z k.toPNat' ω|)
        atTop atTop)
    (hR_half : ∀ (N : ℕ) (q : ℚ) {A : Set GaussOmega},
      MeasurableSet[MeasurableSpace.comap
        (fun ω (i : {i : ℕ+ // (i : ℕ) ≤ N}) ↦ Z i.1 ω) inferInstance] A →
      (1 / 2 : ℝ≥0∞) * gaussMeasure A ≤ gaussMeasure (A ∩ {ω : GaussOmega | 0 ≤ R q N ω})) :
    (1 / 2 : ℝ≥0∞) ≤ gaussMeasure
      {ω : GaussOmega | ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ M < Y q ω} := by
  classical
  let Etarget : Set GaussOmega := {ω | ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ M < Y q ω}
  obtain ⟨k₀, hk₀2, halign⟩ := exists_rat_mem_Ioo_forall_cos_ge_half hab
  let headSum : GaussOmega → ℝ := fun ω ↦
    ∑ k ∈ Finset.Icc 1 (k₀ - 1), (k : ℝ) ^ (-Δ) * |Z k.toPNat' ω|
  let midAbsSum : ℕ → GaussOmega → ℝ := fun N ω ↦
    ∑ k ∈ Finset.Icc k₀ N, (k : ℝ) ^ (-Δ) * |Z k.toPNat' ω|
  have h_step : ∀ B N : ℕ, k₀ ≤ N →
      (1 / 2 : ℝ≥0∞) * gaussMeasure {ω | headSum ω ≤ (B : ℝ) ∧
        M / Real.sqrt 2 + (B : ℝ) + 1 ≤ (1 / 2) * midAbsSum N ω} ≤ gaussMeasure Etarget := by
    intro B N hN
    let P := ↥(Finset.Icc k₀ N) → Bool
    let signPat : GaussOmega → P := fun ω k ↦ decide (0 ≤ Z k.1.toPNat' ω)
    let qFor : P → ℚ := fun p ↦ Classical.choose
      (halign N hN (fun k ↦ if hk : k ∈ Finset.Icc k₀ N then p ⟨k, hk⟩ else true))
    have hqFor_spec : ∀ p : P, a < (qFor p : ℝ) ∧ (qFor p : ℝ) < b ∧
        ∀ k ∈ Finset.Icc k₀ N,
          (if (if hk : k ∈ Finset.Icc k₀ N then p ⟨k, hk⟩ else true) then (1 : ℝ) else -1) *
            Real.cos (superlacunarFreqReal k * (qFor p : ℝ)) ≥ 1 / 2 := fun p ↦
      Classical.choose_spec
        (halign N hN (fun k ↦ if hk : k ∈ Finset.Icc k₀ N then p ⟨k, hk⟩ else true))
    let A : P → Set GaussOmega := fun p ↦ {ω | headSum ω ≤ (B : ℝ) ∧
      M / Real.sqrt 2 + (B : ℝ) + 1 ≤ (1 / 2) * midAbsSum N ω ∧ signPat ω = p}
    let C : P → Set GaussOmega := fun p ↦ A p ∩ {ω | 0 ≤ R (qFor p) N ω}
    have hA_meas_pre : ∀ p : P, MeasurableSet[MeasurableSpace.comap
        (fun ω (i : {i : ℕ+ // (i : ℕ) ≤ N}) ↦ Z i.1 ω) inferInstance] (A p) := by
      intro p
      let mPre := MeasurableSpace.comap (fun ω (i : {i : ℕ+ // (i : ℕ) ≤ N}) ↦ Z i.1 ω)
        inferInstance
      have hm_proj : @Measurable GaussOmega ({i : ℕ+ // (i : ℕ) ≤ N} → ℝ) mPre inferInstance
          (fun ω (i : {i : ℕ+ // (i : ℕ) ≤ N}) ↦ Z i.1 ω) :=
        @measurable_iff_comap_le GaussOmega ({i : ℕ+ // (i : ℕ) ≤ N} → ℝ) mPre inferInstance _
          |>.mpr le_rfl
      have hm_Z : ∀ k : ℕ, 1 ≤ k → k ≤ N → Measurable[mPre] (fun ω ↦ Z k.toPNat' ω) :=
        fun k hk1 hkN ↦ by
          have hk_le : (k.toPNat' : ℕ) ≤ N := (coe_toPNat'_of_pos hk1).symm ▸ hkN
          exact (measurable_pi_apply ⟨k.toPNat', hk_le⟩).comp hm_proj
      have hm_head : Measurable[mPre] headSum := Finset.measurable_sum _ fun k hk ↦
        measurable_const.mul (continuous_abs.measurable.comp
          (hm_Z k (Finset.mem_Icc.mp hk).1 (by have := (Finset.mem_Icc.mp hk).2; omega)))
      have hm_mid : Measurable[mPre] (midAbsSum N) := Finset.measurable_sum _ fun k hk ↦
        measurable_const.mul (continuous_abs.measurable.comp
          (hm_Z k (by have := (Finset.mem_Icc.mp hk).1; omega) (Finset.mem_Icc.mp hk).2))
      have h_eq : A p = ({ω | headSum ω ≤ (B : ℝ)} ∩
            {ω | M / Real.sqrt 2 + (B : ℝ) + 1 ≤ (1 / 2) * midAbsSum N ω}) ∩
          ⋂ k : ↥(Finset.Icc k₀ N),
            if p k then {ω | 0 ≤ Z k.1.toPNat' ω} else {ω | Z k.1.toPNat' ω < 0} := by
        ext ω
        simp only [A, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, signPat, and_assoc]
        refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
        · have hk := congrFun h k
          cases hpk : p k
          · simp only [hpk, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq,
              decide_eq_false_iff_not, not_le] at hk ⊢
            exact hk
          · simp only [hpk, ↓reduceIte, Set.mem_ofPred_eq, decide_eq_true_eq] at hk ⊢
            exact hk
        · ext k; have hk := h k
          cases hpk : p k
          · simp only [hpk, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq,
              decide_eq_false_iff_not, not_le] at hk ⊢
            exact hk
          · simp only [hpk, ↓reduceIte, Set.mem_ofPred_eq, decide_eq_true_eq] at hk ⊢
            exact hk
      rw [h_eq]
      refine ((measurableSet_le hm_head measurable_const).inter
        (measurableSet_le measurable_const (measurable_const.mul hm_mid))).inter
        (MeasurableSet.iInter fun k ↦ ?_)
      have hm_k := hm_Z k.1 (by have := (Finset.mem_Icc.mp k.2).1; omega)
        (Finset.mem_Icc.mp k.2).2
      cases p k
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact measurableSet_lt hm_k measurable_const
      · simp only [↓reduceIte]; exact measurableSet_le measurable_const hm_k
    have hpre_le : MeasurableSpace.comap
        (fun ω (i : {i : ℕ+ // (i : ℕ) ≤ N}) ↦ Z i.1 ω) inferInstance ≤
        (inferInstance : MeasurableSpace GaussOmega) :=
      fun _ ⟨_, hu, hs⟩ ↦ hs ▸ (measurable_pi_iff.mpr fun i ↦ hmZ i.1) hu
    have hA_meas : ∀ p : P, MeasurableSet (A p) := fun p ↦ hpre_le _ (hA_meas_pre p)
    have hC_meas : ∀ p : P, MeasurableSet (C p) := fun p ↦
      (hA_meas p).inter (measurableSet_le measurable_const (hmR (qFor p) N))
    have hC_disj : Pairwise fun p₁ p₂ ↦ Disjoint (C p₁) (C p₂) := fun p₁ p₂ hp ↦
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hp (h1.1.2.2.symm.trans h2.1.2.2)
    have hA_disj : Pairwise fun p₁ p₂ ↦ Disjoint (A p₁) (A p₂) := fun p₁ p₂ hp ↦
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hp (h1.2.2.symm.trans h2.2.2)
    have hA_union : (⋃ p : P, A p) = {ω | headSum ω ≤ (B : ℝ) ∧
        M / Real.sqrt 2 + (B : ℝ) + 1 ≤ (1 / 2) * midAbsSum N ω} := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, A]
      exact ⟨fun ⟨_, h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨signPat ω, h1, h2, rfl⟩⟩
    have hC_sub : (⋃ p : P, C p) ∩ Ωconv ⊆ Etarget := by
      intro ω ⟨hU, hω⟩
      obtain ⟨p, hpA, hpTail⟩ := Set.mem_iUnion.mp hU
      obtain ⟨hqa, hqb, hcos⟩ := hqFor_spec p
      refine ⟨qFor p, hqa, hqb, ?_⟩
      rw [hdecomp ω hω (qFor p) N]
      have hhead_le : -(B : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (k₀ - 1),
          nuCosCoeff Δ (qFor p) k.toPNat' * Z k.toPNat' ω := by
        have h_abs : ∑ k ∈ Finset.Icc 1 (k₀ - 1),
            |nuCosCoeff Δ (qFor p) k.toPNat' * Z k.toPNat' ω| ≤ headSum ω := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkn : (k.toPNat' : ℕ) = k :=
            coe_toPNat'_of_pos (by have := (Finset.mem_Icc.mp hk).1; omega)
          simp only [nuCosCoeff, hkn, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        exact (neg_le_neg hpA.1).trans
          (neg_le_of_abs_le ((Finset.abs_sum_le_sum_abs _ _).trans h_abs))
      have hmid_le : (1 / 2) * midAbsSum N ω ≤
          ∑ k ∈ Finset.Icc k₀ N, nuCosCoeff Δ (qFor p) k.toPNat' * Z k.toPNat' ω := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkn : (k.toPNat' : ℕ) = k :=
          coe_toPNat'_of_pos (by have := (Finset.mem_Icc.mp hk).1; omega)
        have hcos_k := hcos k hk; simp only [hk, ↓reduceDIte] at hcos_k
        have hpat_k := congrFun hpA.2.2 ⟨k, hk⟩
        have hprod : (1 / 2) * |Z k.toPNat' ω| ≤
            Real.cos (superlacunarFreqReal k * (qFor p : ℝ)) * Z k.toPNat' ω := by
          cases hpk : p ⟨k, hk⟩
          · simp only [hpk, Bool.false_eq_true, ↓reduceIte] at hcos_k
            have hneg : Z k.toPNat' ω < 0 := by simpa [signPat, hpk] using hpat_k
            rw [abs_of_neg hneg]; nlinarith [hcos_k, hneg]
          · simp only [hpk, ↓reduceIte] at hcos_k
            have hnonneg : 0 ≤ Z k.toPNat' ω := by simpa [signPat, hpk] using hpat_k
            rw [abs_of_nonneg hnonneg]; nlinarith [hcos_k, hnonneg]
        calc (1 / 2) * ((k : ℝ) ^ (-Δ) * |Z k.toPNat' ω|)
            = (k : ℝ) ^ (-Δ) * ((1 / 2) * |Z k.toPNat' ω|) := by ring
          _ ≤ (k : ℝ) ^ (-Δ) *
              (Real.cos (superlacunarFreqReal k * (qFor p : ℝ)) * Z k.toPNat' ω) :=
              mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          _ = nuCosCoeff Δ (qFor p) k.toPNat' * Z k.toPNat' ω := by
              simp only [nuCosCoeff, hkn]; ring
      have hsplit : ∑ k ∈ Finset.Icc 1 N, nuCosCoeff Δ (qFor p) k.toPNat' * Z k.toPNat' ω =
          ∑ k ∈ Finset.Icc 1 (k₀ - 1), nuCosCoeff Δ (qFor p) k.toPNat' * Z k.toPNat' ω +
          ∑ k ∈ Finset.Icc k₀ N, nuCosCoeff Δ (qFor p) k.toPNat' * Z k.toPNat' ω := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
            simp only [Finset.mem_Icc] at h1 h2; omega),
          show Finset.Icc 1 (k₀ - 1) ∪ Finset.Icc k₀ N = Finset.Icc 1 N by
            ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega]
      have hsum_gt : M / Real.sqrt 2 <
          ∑ k ∈ Finset.Icc 1 N, nuCosCoeff Δ (qFor p) k.toPNat' * Z k.toPNat' ω +
            R (qFor p) N ω := by
        have htail_nn : 0 ≤ R (qFor p) N ω := hpTail
        rw [hsplit]; linarith [hpA.2.1, hhead_le, hmid_le, htail_nn]
      have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
      calc M = Real.sqrt 2 * (M / Real.sqrt 2) := by field_simp [hsqrt_pos.ne']
        _ < Real.sqrt 2 *
            (∑ k ∈ Finset.Icc 1 N, nuCosCoeff Δ (qFor p) k.toPNat' * Z k.toPNat' ω +
              R (qFor p) N ω) := mul_lt_mul_of_pos_left hsum_gt hsqrt_pos
    have h_ae_eq : gaussMeasure ((⋃ p : P, C p) ∩ Ωconv) = gaussMeasure (⋃ p : P, C p) :=
      measure_congr (by filter_upwards [hconv_ae] with ω hω; simp [hω])
    have h_half_sum : (1 / 2 : ℝ≥0∞) * gaussMeasure (⋃ p : P, A p) ≤
        gaussMeasure (⋃ p : P, C p) := by
      rw [(measure_iUnion hA_disj hA_meas).trans (tsum_fintype _),
        (measure_iUnion hC_disj hC_meas).trans (tsum_fintype _), Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ ↦ hR_half N (qFor p) (hA_meas_pre p)
    calc (1 / 2 : ℝ≥0∞) * gaussMeasure {ω | headSum ω ≤ (B : ℝ) ∧
            M / Real.sqrt 2 + (B : ℝ) + 1 ≤ (1 / 2) * midAbsSum N ω}
        = (1 / 2 : ℝ≥0∞) * gaussMeasure (⋃ p : P, A p) := by rw [hA_union]
      _ ≤ gaussMeasure (⋃ p : P, C p) := h_half_sum
      _ = gaussMeasure ((⋃ p : P, C p) ∩ Ωconv) := h_ae_eq.symm
      _ ≤ gaussMeasure Etarget := measure_mono hC_sub
  let G : ℕ → ℕ → Set GaussOmega := fun B m ↦ {ω | headSum ω ≤ (B : ℝ) ∧
    M / Real.sqrt 2 + (B : ℝ) + 1 ≤ (1 / 2) * midAbsSum (k₀ + m) ω}
  have hG_mono : ∀ B : ℕ, Monotone (G B) := fun B m₁ m₂ hm ω hω ↦ ⟨hω.1, hω.2.trans <|
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (by omega))
      fun _ _ _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (abs_nonneg _)) (by norm_num)⟩
  have hk0_pos : 0 < k₀ := by omega
  have hB_bound : ∀ B : ℕ, (1 / 2 : ℝ≥0∞) * gaussMeasure {ω | headSum ω ≤ (B : ℝ)} ≤
      gaussMeasure Etarget := fun B ↦ by
    have hle_union : (1 / 2 : ℝ≥0∞) * gaussMeasure (⋃ m : ℕ, G B m) ≤ gaussMeasure Etarget :=
      le_of_tendsto (ENNReal.Tendsto.const_mul
          (tendsto_measure_iUnion_atTop (hG_mono B)) (Or.inr (by norm_num)))
        (Eventually.of_forall fun m ↦ h_step B (k₀ + m) (by omega))
    have hsub_head : gaussMeasure {ω | headSum ω ≤ (B : ℝ)} ≤ gaussMeasure (⋃ m : ℕ, G B m) := by
      have h_ae_sub : ∀ᵐ ω ∂gaussMeasure,
          ω ∈ {ω : GaussOmega | headSum ω ≤ (B : ℝ)} → ω ∈ ⋃ m : ℕ, G B m := by
        filter_upwards [hdivZ k₀.toPNat'] with ω hω hhead
        have hω' : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc k₀ N, (k : ℝ) ^ (-Δ) * |Z k.toPNat' ω|)
            atTop atTop := by simpa [coe_toPNat'_of_pos hk0_pos] using hω
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
          (hω'.eventually_ge_atTop (2 * (M / Real.sqrt 2 + (B : ℝ) + 1)))
        exact Set.mem_iUnion.mpr ⟨N₀, hhead, by have := hN₀ (k₀ + N₀) (by omega); linarith⟩
      calc gaussMeasure {ω | headSum ω ≤ (B : ℝ)}
          = gaussMeasure ({ω | headSum ω ≤ (B : ℝ)} ∩ ⋃ m : ℕ, G B m) :=
            measure_congr (by filter_upwards [h_ae_sub] with ω hω
                              exact ⟨fun h ↦ ⟨h, hω h⟩, fun h ↦ h.1⟩)
        _ ≤ gaussMeasure (⋃ m : ℕ, G B m) := measure_mono Set.inter_subset_right
    exact (mul_le_mul_of_nonneg_left hsub_head bot_le).trans hle_union
  have hhead_tend : Tendsto (fun B : ℕ ↦
      (1 / 2 : ℝ≥0∞) * gaussMeasure {ω | headSum ω ≤ (B : ℝ)}) atTop
      (𝓝 ((1 / 2 : ℝ≥0∞) * gaussMeasure Set.univ)) := by
    have hmono : Monotone (fun B : ℕ ↦ {ω : GaussOmega | headSum ω ≤ (B : ℝ)}) :=
      fun _ _ hB ω (hω : headSum ω ≤ _) ↦ hω.trans (Nat.cast_le.mpr hB)
    have ht := tendsto_measure_iUnion_atTop (μ := gaussMeasure) hmono
    rw [show (⋃ B : ℕ, {ω : GaussOmega | headSum ω ≤ (B : ℝ)}) = Set.univ from by
      ext ω; simpa using exists_nat_ge (headSum ω)] at ht
    exact ENNReal.Tendsto.const_mul ht (Or.inr (by norm_num))
  rw [measure_univ, mul_one] at hhead_tend
  exact le_of_tendsto hhead_tend (Eventually.of_forall hB_bound)

private lemma measurableSet_exists_tendsto_gt_with {X : Type*} [MeasurableSpace X]
    (u : ℕ → X → ℝ) (hu : ∀ N : ℕ, Measurable (u N)) (c : ℝ) :
    MeasurableSet {x : X | ∃ L : ℝ, Tendsto (fun N : ℕ ↦ u N x) atTop (𝓝 L) ∧ c < L} := by
  have hsm : ∀ N : ℕ, StronglyMeasurable (u N) := fun N ↦ (hu N).stronglyMeasurable
  have hconv : MeasurableSet {x : X | ∃ L : ℝ, Tendsto (fun N : ℕ ↦ u N x) atTop (𝓝 L)} :=
    StronglyMeasurable.measurableSet_exists_tendsto hsm
  have hlim : Measurable (fun x : X ↦ limUnder atTop (fun N : ℕ ↦ u N x)) :=
    (StronglyMeasurable.limUnder hsm).measurable
  have heq : {x : X | ∃ L : ℝ, Tendsto (fun N : ℕ ↦ u N x) atTop (𝓝 L) ∧ c < L} =
      {x : X | ∃ L : ℝ, Tendsto (fun N : ℕ ↦ u N x) atTop (𝓝 L)} ∩
        {x : X | c < limUnder atTop (fun N : ℕ ↦ u N x)} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨L, hL, hc⟩ ↦ ⟨⟨L, hL⟩, hL.limUnder_eq ▸ hc⟩,
      fun ⟨⟨L, hL⟩, hc⟩ ↦ ⟨L, hL, hL.limUnder_eq.symm ▸ hc⟩⟩
  rw [heq]
  exact hconv.inter (measurableSet_lt measurable_const hlim)

private lemma measurableSet_tailUnbounded_helper {X : Type*} [MeasurableSpace X]
    (u : ℚ → ℕ → ℕ → X → ℝ) (a b : ℝ) (N₀ : ℕ)
    (hu : ∀ q : ℚ, ∀ m ≥ N₀, ∀ N : ℕ, Measurable (u q m N)) :
    MeasurableSet {x : X | ∃ n : ℕ, N₀ ≤ n ∧ ∀ m ≥ n, ∀ M : ℕ, ∃ q : ℚ,
      a < (q : ℝ) ∧ (q : ℝ) < b ∧
      ∃ L : ℝ, Tendsto (fun N : ℕ ↦ u q m N x) atTop (𝓝 L) ∧ (M : ℝ) < L} := by
  have heq : {x : X | ∃ n : ℕ, N₀ ≤ n ∧ ∀ m ≥ n, ∀ M : ℕ, ∃ q : ℚ,
      a < (q : ℝ) ∧ (q : ℝ) < b ∧
      ∃ L : ℝ, Tendsto (fun N : ℕ ↦ u q m N x) atTop (𝓝 L) ∧ (M : ℝ) < L} =
      ⋃ n : {n : ℕ // N₀ ≤ n}, ⋂ m : {m : ℕ // n.1 ≤ m}, ⋂ M : ℕ,
        ⋃ q : {q : ℚ // a < (q : ℝ) ∧ (q : ℝ) < b},
          {x : X | ∃ L : ℝ, Tendsto (fun N : ℕ ↦ u q.1 m.1 N x) atTop (𝓝 L) ∧ (M : ℝ) < L} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Subtype.exists]
    constructor
    · rintro ⟨n, hnN₀, hn⟩
      exact ⟨n, hnN₀, fun m M ↦ by
        obtain ⟨q, hqa, hqb, hL⟩ := hn m.1 m.2 M
        exact ⟨q, ⟨hqa, hqb⟩, hL⟩⟩
    · rintro ⟨n, hnN₀, hn⟩
      exact ⟨n, hnN₀, fun m hm M ↦ by
        obtain ⟨q, ⟨hqa, hqb⟩, hL⟩ := hn ⟨m, hm⟩ M
        exact ⟨q, hqa, hqb, hL⟩⟩
  rw [heq]
  refine MeasurableSet.iUnion fun n ↦ MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun M ↦
    MeasurableSet.iUnion fun q ↦ ?_
  exact measurableSet_exists_tendsto_gt_with (u q.1 m.1)
    (fun N ↦ hu q.1 m.1 (n.2.trans m.2) N) (M : ℝ)

private lemma measurable_finsetSum_two_const_mul_with {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (c₁ c₂ : ι → ℝ) (f₁ f₂ : ι → X → ℝ)
    (hf₁ : ∀ i ∈ s, Measurable (f₁ i)) (hf₂ : ∀ i ∈ s, Measurable (f₂ i)) :
    Measurable (fun x ↦ ∑ i ∈ s, (c₁ i * f₁ i x + c₂ i * f₂ i x)) :=
  Finset.measurable_sum s fun i hi ↦
    (measurable_const.mul (hf₁ i hi)).add (measurable_const.mul (hf₂ i hi))

private lemma measurableSet_tailUnbounded_pairSigma_of_coeffs
    (c₁ c₂ : ℚ → ℕ+ → ℝ) (a b : ℝ) :
    MeasurableSet[limsup (fun N : ℕ ↦
      MeasurableSpace.comap
        (fun ω (k : {k : ℕ+ // N ≤ (k : ℕ)}) ↦ (kappa (posNz k.1) ω, kappa (negNz k.1) ω))
        inferInstance) atTop]
      {ω : GaussOmega | ∃ n : ℕ, ∀ m ≥ n, ∀ M : ℕ, ∃ q : ℚ,
        a < (q : ℝ) ∧ (q : ℝ) < b ∧
        ∃ L : ℝ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (m + 1) N,
          (c₁ q k.toPNat' * kappa (posNz k.toPNat') ω +
            c₂ q k.toPNat' * kappa (negNz k.toPNat') ω)) atTop (𝓝 L) ∧ (M : ℝ) < L} := by
  let t : ℕ → MeasurableSpace GaussOmega := fun N ↦
    MeasurableSpace.comap
      (fun ω (k : {k : ℕ+ // N ≤ (k : ℕ)}) ↦ (kappa (posNz k.1) ω, kappa (negNz k.1) ω))
      inferInstance
  let u : ℚ → ℕ → ℕ → GaussOmega → ℝ := fun q m N ω ↦ ∑ k ∈ Finset.Icc (m + 1) N,
    (c₁ q k.toPNat' * kappa (posNz k.toPNat') ω + c₂ q k.toPNat' * kappa (negNz k.toPNat') ω)
  have h_each : ∀ N₀ : ℕ, MeasurableSet[t N₀]
      {ω : GaussOmega | ∃ n : ℕ, ∀ m ≥ n, ∀ M : ℕ, ∃ q : ℚ,
        a < (q : ℝ) ∧ (q : ℝ) < b ∧
        ∃ L : ℝ, Tendsto (fun N : ℕ ↦ u q m N ω) atTop (𝓝 L) ∧ (M : ℝ) < L} := by
    intro N₀
    have hm_proj : @Measurable GaussOmega ({j : ℕ+ // N₀ ≤ (j : ℕ)} → ℝ × ℝ) (t N₀)
        inferInstance
        (fun ω (j : {j : ℕ+ // N₀ ≤ (j : ℕ)}) ↦ (kappa (posNz j.1) ω, kappa (negNz j.1) ω)) :=
      @measurable_iff_comap_le GaussOmega ({j : ℕ+ // N₀ ≤ (j : ℕ)} → ℝ × ℝ)
        (t N₀) inferInstance _ |>.mpr le_rfl
    have hm_pos : ∀ k : ℕ, N₀ < k → Measurable[t N₀] (fun ω ↦ kappa (posNz k.toPNat') ω) :=
      fun k hk ↦ by
        have hk_ge : N₀ ≤ (k.toPNat' : ℕ) := by rw [coe_toPNat'_of_pos (by omega)]; omega
        exact measurable_fst.comp ((measurable_pi_apply ⟨k.toPNat', hk_ge⟩).comp hm_proj)
    have hm_neg : ∀ k : ℕ, N₀ < k → Measurable[t N₀] (fun ω ↦ kappa (negNz k.toPNat') ω) :=
      fun k hk ↦ by
        have hk_ge : N₀ ≤ (k.toPNat' : ℕ) := by rw [coe_toPNat'_of_pos (by omega)]; omega
        exact measurable_snd.comp ((measurable_pi_apply ⟨k.toPNat', hk_ge⟩).comp hm_proj)
    have hE_eq : {ω : GaussOmega | ∃ n : ℕ, ∀ m ≥ n, ∀ M : ℕ, ∃ q : ℚ,
        a < (q : ℝ) ∧ (q : ℝ) < b ∧
        ∃ L : ℝ, Tendsto (fun N : ℕ ↦ u q m N ω) atTop (𝓝 L) ∧ (M : ℝ) < L} =
        {ω : GaussOmega | ∃ n : ℕ, N₀ ≤ n ∧ ∀ m ≥ n, ∀ M : ℕ, ∃ q : ℚ,
          a < (q : ℝ) ∧ (q : ℝ) < b ∧
          ∃ L : ℝ, Tendsto (fun N : ℕ ↦ u q m N ω) atTop (𝓝 L) ∧ (M : ℝ) < L} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨n, hn⟩ ↦ ⟨max n N₀, le_max_right _ _,
          fun m hm M ↦ hn m ((le_max_left n N₀).trans hm) M⟩,
        fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩
    rw [hE_eq]
    refine @measurableSet_tailUnbounded_helper GaussOmega (t N₀) u a b N₀ fun q m hm N ↦ ?_
    exact @measurable_finsetSum_two_const_mul_with GaussOmega ℕ (t N₀) (Finset.Icc (m + 1) N)
      (fun k ↦ c₁ q k.toPNat') (fun k ↦ c₂ q k.toPNat')
      (fun k ω ↦ kappa (posNz k.toPNat') ω) (fun k ω ↦ kappa (negNz k.toPNat') ω)
      (fun k hk ↦ hm_pos k (by have := (Finset.mem_Icc.mp hk).1; omega))
      (fun k hk ↦ hm_neg k (by have := (Finset.mem_Icc.mp hk).1; omega))
  have h_sup : ∀ N : ℕ, MeasurableSet[⨆ m ≥ N, t m]
      {ω : GaussOmega | ∃ n : ℕ, ∀ m ≥ n, ∀ M : ℕ, ∃ q : ℚ,
        a < (q : ℝ) ∧ (q : ℝ) < b ∧
        ∃ L : ℝ, Tendsto (fun N : ℕ ↦ u q m N ω) atTop (𝓝 L) ∧ (M : ℝ) < L} :=
    fun N ↦ (le_iSup₂ (f := fun m _ ↦ t m) N (le_refl N)) _ (h_each N)
  have h_inf : MeasurableSet[⨅ N : ℕ, ⨆ m ≥ N, t m]
      {ω : GaussOmega | ∃ n : ℕ, ∀ m ≥ n, ∀ M : ℕ, ∃ q : ℚ,
        a < (q : ℝ) ∧ (q : ℝ) < b ∧
        ∃ L : ℝ, Tendsto (fun N : ℕ ↦ u q m N ω) atTop (𝓝 L) ∧ (M : ℝ) < L} := by
    rw [MeasurableSpace.measurableSet_iInf]; exact h_sup
  rwa [limsup_eq_iInf_iSup_of_nat]

private lemma measure_nonneg_ge_half_of_negOmega (f : GaussOmega → ℝ) (hm : Measurable f)
    (hneg : ∀ᵐ ω ∂gaussMeasure, f (negOmega ω) = -f ω) :
    (1 / 2 : ℝ≥0∞) ≤ gaussMeasure {ω : GaussOmega | 0 ≤ f ω} := by
  have hmeas : MeasurableSet {ω : GaussOmega | 0 ≤ f ω} := measurableSet_le measurable_const hm
  have hsymm : gaussMeasure {ω : GaussOmega | 0 ≤ f ω} =
      gaussMeasure {ω : GaussOmega | f ω ≤ 0} := by
    calc gaussMeasure {ω : GaussOmega | 0 ≤ f ω}
        = gaussMeasure (negOmega ⁻¹' {ω : GaussOmega | 0 ≤ f ω}) :=
          (measurePreserving_negOmega.measure_preimage hmeas.nullMeasurableSet).symm
      _ = gaussMeasure {ω : GaussOmega | 0 ≤ -f ω} := by
          refine measure_congr ?_; filter_upwards [hneg] with ω hω; simp [hω]
      _ = gaussMeasure {ω : GaussOmega | f ω ≤ 0} := by congr 1; ext ω; simp
  have huniv : ({ω : GaussOmega | 0 ≤ f ω} ∪ {ω : GaussOmega | f ω ≤ 0}) = Set.univ := by
    ext ω; simp [le_total]
  have hsum : (1 : ℝ≥0∞) ≤ 2 * gaussMeasure {ω : GaussOmega | 0 ≤ f ω} := by
    calc (1 : ℝ≥0∞) = gaussMeasure Set.univ := measure_univ.symm
      _ = gaussMeasure ({ω : GaussOmega | 0 ≤ f ω} ∪ {ω : GaussOmega | f ω ≤ 0}) := by rw [huniv]
      _ ≤ gaussMeasure {ω : GaussOmega | 0 ≤ f ω} +
            gaussMeasure {ω : GaussOmega | f ω ≤ 0} := measure_union_le _ _
      _ = 2 * gaussMeasure {ω : GaussOmega | 0 ≤ f ω} := by rw [← hsymm, two_mul]
  calc (1 / 2 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ * 1 := by simp [one_div]
    _ ≤ (2 : ℝ≥0∞)⁻¹ * (2 * gaussMeasure {ω : GaussOmega | 0 ≤ f ω}) :=
        mul_le_mul_of_nonneg_left hsum bot_le
    _ = gaussMeasure {ω : GaussOmega | 0 ≤ f ω} := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

private lemma measurableSet_forall_exists_rat_gt {Y : ℚ → GaussOmega → ℝ}
    (hm : ∀ q : ℚ, Measurable (Y q)) (a b : ℝ) :
    MeasurableSet {ω : GaussOmega | ∀ M : ℝ, ∃ q : ℚ,
      a < (q : ℝ) ∧ (q : ℝ) < b ∧ M < Y q ω} := by
  rw [show {ω : GaussOmega | ∀ M : ℝ, ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ M < Y q ω} =
      ⋂ M : ℕ, ⋃ q : {q : ℚ // a < (q : ℝ) ∧ (q : ℝ) < b}, {ω | (M : ℝ) < Y q.1 ω} by
    ext ω; simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists]
    refine ⟨fun h M ↦ by obtain ⟨q, h1, h2, hgt⟩ := h (M : ℝ); exact ⟨q, ⟨h1, h2⟩, hgt⟩,
      fun h M ↦ by obtain ⟨K, hK⟩ := exists_nat_ge M; obtain ⟨q, ⟨h1, h2⟩, hgt⟩ := h K
                   exact ⟨q, h1, h2, hK.trans_lt hgt⟩⟩]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun q ↦
    measurableSet_lt measurable_const (hm q.1)

private lemma measurableSet_forall_exists_rat_lt {Y : ℚ → GaussOmega → ℝ}
    (hm : ∀ q : ℚ, Measurable (Y q)) (a b : ℝ) :
    MeasurableSet {ω : GaussOmega | ∀ M : ℝ, ∃ q : ℚ,
      a < (q : ℝ) ∧ (q : ℝ) < b ∧ Y q ω < -M} := by
  rw [show {ω : GaussOmega | ∀ M : ℝ, ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ Y q ω < -M} =
      ⋂ M : ℕ, ⋃ q : {q : ℚ // a < (q : ℝ) ∧ (q : ℝ) < b}, {ω | Y q.1 ω < -(M : ℝ)} by
    ext ω; simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists]
    refine ⟨fun h M ↦ by obtain ⟨q, h1, h2, hlt⟩ := h (M : ℝ); exact ⟨q, ⟨h1, h2⟩, hlt⟩,
      fun h M ↦ by obtain ⟨K, hK⟩ := exists_nat_ge M; obtain ⟨q, ⟨h1, h2⟩, hlt⟩ := h K
                   exact ⟨q, h1, h2, hlt.trans_le (neg_le_neg hK)⟩⟩]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun q ↦
    measurableSet_lt (hm q.1) measurable_const

private lemma measure_exists_rat_lt_ge_half_of_negOmega {Y : ℝ → GaussOmega → ℝ}
    (hmY : ∀ q : ℚ, Measurable (Y (q : ℝ)))
    (hneg_ae : ∀ᵐ ω ∂gaussMeasure, ∀ q : ℚ, Y (q : ℝ) (negOmega ω) = -Y (q : ℝ) ω)
    {a b M : ℝ} (hpos : (1 / 2 : ℝ≥0∞) ≤ gaussMeasure {ω : GaussOmega | ∃ q : ℚ,
      a < (q : ℝ) ∧ (q : ℝ) < b ∧ M < Y (q : ℝ) ω}) :
    (1 / 2 : ℝ≥0∞) ≤ gaussMeasure {ω : GaussOmega | ∃ q : ℚ,
      a < (q : ℝ) ∧ (q : ℝ) < b ∧ Y (q : ℝ) ω < -M} := by
  let En := {ω : GaussOmega | ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ Y (q : ℝ) ω < -M}
  let Ep := {ω : GaussOmega | ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ M < Y (q : ℝ) ω}
  have hmeas : MeasurableSet En := by
    rw [show En = ⋃ q : {q : ℚ // a < (q : ℝ) ∧ (q : ℝ) < b}, {ω | Y (q.1 : ℝ) ω < -M} by
      ext ω; simp only [En, Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists]; tauto]
    exact MeasurableSet.iUnion fun q ↦ measurableSet_lt (hmY q.1) measurable_const
  have hae : gaussMeasure (negOmega ⁻¹' En) = gaussMeasure Ep := measure_congr <| by
    filter_upwards [hneg_ae] with ω hω
    refine ⟨?_, ?_⟩
    · rintro ⟨q, h1, h2, hlt⟩; refine ⟨q, h1, h2, ?_⟩; rw [hω q] at hlt; linarith
    · rintro ⟨q, h1, h2, hgt⟩; refine ⟨q, h1, h2, ?_⟩; rw [hω q]; linarith
  have hpre : gaussMeasure En = gaussMeasure (negOmega ⁻¹' En) :=
    (measurePreserving_negOmega.measure_preimage hmeas.nullMeasurableSet).symm
  rw [show {ω : GaussOmega | ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ Y (q : ℝ) ω < -M} = En from rfl,
    hpre, hae]
  exact hpos

private lemma measure_forall_exists_rat_lt_eq_one_of_negOmega {Y : ℝ → GaussOmega → ℝ}
    (hmY : ∀ q : ℚ, Measurable (Y (q : ℝ)))
    (hneg_ae : ∀ᵐ ω ∂gaussMeasure, ∀ q : ℚ, Y (q : ℝ) (negOmega ω) = -Y (q : ℝ) ω)
    {a b : ℝ} (hpos : gaussMeasure {ω : GaussOmega | ∀ M : ℝ, ∃ q : ℚ,
      a < (q : ℝ) ∧ (q : ℝ) < b ∧ M < Y (q : ℝ) ω} = 1) :
    gaussMeasure {ω : GaussOmega | ∀ M : ℝ, ∃ q : ℚ,
      a < (q : ℝ) ∧ (q : ℝ) < b ∧ Y (q : ℝ) ω < -M} = 1 := by
  let Ep := {ω : GaussOmega | ∀ M : ℝ, ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ M < Y (q : ℝ) ω}
  let En := {ω : GaussOmega | ∀ M : ℝ, ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ Y (q : ℝ) ω < -M}
  have hmeas_En : MeasurableSet En := measurableSet_forall_exists_rat_lt (fun q ↦ hmY q) a b
  have h_ae_eq : gaussMeasure (negOmega ⁻¹' En) = gaussMeasure Ep := measure_congr <| by
    filter_upwards [hneg_ae] with ω hω
    refine ⟨fun h M ↦ ?_, fun h M ↦ ?_⟩
    · obtain ⟨q, hqa, hqb, hlt⟩ := h M; refine ⟨q, hqa, hqb, ?_⟩; rw [hω q] at hlt; linarith
    · obtain ⟨q, hqa, hqb, hgt⟩ := h M; refine ⟨q, hqa, hqb, ?_⟩; rw [hω q]; linarith
  have hpre : gaussMeasure En = gaussMeasure (negOmega ⁻¹' En) :=
    (measurePreserving_negOmega.measure_preimage hmeas_En.nullMeasurableSet).symm
  rw [show {ω : GaussOmega | ∀ M : ℝ, ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ Y (q : ℝ) ω < -M} = En
      from rfl, hpre, h_ae_eq]
  exact hpos

private lemma measure_forall_exists_rat_gt_eq_one_core {a b : ℝ}
    (Y : ℚ → GaussOmega → ℝ) (hmY : ∀ q : ℚ, Measurable (Y q))
    (u : ℚ → ℕ → ℕ → GaussOmega → ℝ) (B : ℕ → GaussOmega → ℝ)
    (h_half : ∀ M : ℕ, (1 / 2 : ℝ≥0∞) ≤ gaussMeasure {ω : GaussOmega | ∃ q : ℚ,
      a < (q : ℝ) ∧ (q : ℝ) < b ∧ (M : ℝ) < Y q ω})
    (h_tail_meas : MeasurableSet[limsup (fun N : ℕ ↦
      MeasurableSpace.comap
        (fun ω (k : {k : ℕ+ // N ≤ (k : ℕ)}) ↦ (kappa (posNz k.1) ω, kappa (negNz k.1) ω))
        inferInstance) atTop]
      {ω : GaussOmega | ∃ n : ℕ, ∀ m ≥ n, ∀ M : ℕ, ∃ q : ℚ,
        a < (q : ℝ) ∧ (q : ℝ) < b ∧
        ∃ L : ℝ, Tendsto (fun N : ℕ ↦ u q m N ω) atTop (𝓝 L) ∧ (M : ℝ) < L})
    (h_tail_equiv : ∀ᵐ ω ∂gaussMeasure, ∀ m : ℕ, ∀ q : ℚ, ∃ L : ℝ,
      Tendsto (fun N : ℕ ↦ u q m N ω) atTop (𝓝 L) ∧ |Y q ω / Real.sqrt 2 - L| ≤ B m ω) :
    gaussMeasure {ω : GaussOmega | ∀ M : ℝ, ∃ q : ℚ,
      a < (q : ℝ) ∧ (q : ℝ) < b ∧ M < Y q ω} = 1 := by
  let E := {ω : GaussOmega | ∀ M : ℝ, ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ M < Y q ω}
  let U : ℕ → Set GaussOmega := fun M ↦
    {ω | ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ (M : ℝ) < Y q ω}
  have hU_meas : ∀ M : ℕ, MeasurableSet (U M) := fun M ↦ by
    rw [show U M = ⋃ q : {q : ℚ // a < (q : ℝ) ∧ (q : ℝ) < b}, {ω | (M : ℝ) < Y q.1 ω} by
      ext ω; simp only [U, Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists]; tauto]
    exact MeasurableSet.iUnion fun q ↦ measurableSet_lt measurable_const (hmY q.1)
  have hE_eq : E = ⋂ M : ℕ, U M := by
    ext ω; simp only [E, U, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h M ↦ h (M : ℝ), fun h M ↦ ?_⟩
    obtain ⟨K, hK⟩ := exists_nat_ge M; obtain ⟨q, hqa, hqb, hlt⟩ := h K
    exact ⟨q, hqa, hqb, hK.trans_lt hlt⟩
  have hE_ge : (1 / 2 : ℝ≥0∞) ≤ gaussMeasure E := by
    have htend := tendsto_measure_iInter_atTop (fun M ↦ (hU_meas M).nullMeasurableSet)
      (fun M₁ M₂ hM ω ⟨q, hqa, hqb, hlt⟩ ↦ ⟨q, hqa, hqb, (Nat.cast_le.mpr hM).trans_lt hlt⟩)
      ⟨0, measure_ne_top gaussMeasure _⟩
    rw [← hE_eq] at htend
    exact ge_of_tendsto htend (Eventually.of_forall h_half)
  let Etail := {ω : GaussOmega | ∃ n : ℕ, ∀ m ≥ n, ∀ M : ℕ, ∃ q : ℚ,
    a < (q : ℝ) ∧ (q : ℝ) < b ∧
    ∃ L : ℝ, Tendsto (fun N : ℕ ↦ u q m N ω) atTop (𝓝 L) ∧ (M : ℝ) < L}
  have h_ae_iff : gaussMeasure E = gaussMeasure Etail := measure_congr <| by
    filter_upwards [h_tail_equiv] with ω hω
    have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
    refine ⟨fun hEω ↦ ⟨0, fun m _ M ↦ ?_⟩, fun ⟨n, hn⟩ M ↦ ?_⟩
    · obtain ⟨q, hqa, hqb, hgt⟩ := hEω (Real.sqrt 2 * ((M : ℝ) + B m ω))
      obtain ⟨L, hL, hdiff⟩ := hω m q
      have hdiv : (M : ℝ) + B m ω < Y q ω / Real.sqrt 2 := by
        rw [lt_div_iff₀ hsqrt_pos]; linarith [mul_comm (Real.sqrt 2) ((M : ℝ) + B m ω)]
      exact ⟨q, hqa, hqb, L, hL, by linarith [(le_abs_self _).trans hdiff]⟩
    · obtain ⟨K, hK⟩ := exists_nat_ge (M / Real.sqrt 2 + B n ω)
      obtain ⟨q, hqa, hqb, L, hL, hKL⟩ := hn n le_rfl K
      obtain ⟨L', hL', hdiff⟩ := hω n q
      rw [tendsto_nhds_unique hL hL'] at hKL
      have hdiv : M / Real.sqrt 2 < Y q ω / Real.sqrt 2 := by
        linarith [neg_le_abs (Y q ω / Real.sqrt 2 - L'), hdiff]
      exact ⟨q, hqa, hqb, (div_lt_div_iff_of_pos_right hsqrt_pos).mp hdiv⟩
  have h01 := measure_tail_eq_zero_or_one_of_symGauss h_tail_meas
  rw [← h_ae_iff] at h01
  rcases h01 with h0 | h1
  · exfalso; rw [h0] at hE_ge; norm_num at hE_ge
  · exact h1

private lemma ae_forall_rat_interval_unbounded_real_core {Y : ℝ → GaussOmega → ℝ}
    (hmY : ∀ q : ℚ, Measurable (Y (q : ℝ)))
    (hpos : ∀ {a b : ℝ}, a < b → gaussMeasure {ω : GaussOmega | ∀ M : ℝ, ∃ q : ℚ,
      a < (q : ℝ) ∧ (q : ℝ) < b ∧ M < Y (q : ℝ) ω} = 1)
    (hneg : ∀ {a b : ℝ}, a < b → gaussMeasure {ω : GaussOmega | ∀ M : ℝ, ∃ q : ℚ,
      a < (q : ℝ) ∧ (q : ℝ) < b ∧ Y (q : ℝ) ω < -M} = 1) :
    ∀ᵐ ω ∂gaussMeasure, ∀ a b : ℝ, a < b → ∀ M : ℝ,
      (∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ M < Y (q : ℝ) ω) ∧
      (∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ Y (q : ℝ) ω < -M) ∧
      (∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ M < |Y (q : ℝ) ω|) := by
  have hae_pair : ∀ᵐ ω ∂gaussMeasure, ∀ p : {p : ℚ × ℚ // p.1 < p.2},
      (∀ M : ℝ, ∃ q : ℚ, (p.1.1 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (p.1.2 : ℝ) ∧ M < Y (q : ℝ) ω) ∧
      (∀ M : ℝ, ∃ q : ℚ, (p.1.1 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (p.1.2 : ℝ) ∧ Y (q : ℝ) ω < -M) := by
    rw [ae_all_iff]; intro ⟨⟨p, r⟩, hpr⟩
    have hprR : (p : ℝ) < (r : ℝ) := Rat.cast_lt.mpr hpr
    have hp : ∀ᵐ ω ∂gaussMeasure, ∀ M : ℝ, ∃ q : ℚ,
        (p : ℝ) < (q : ℝ) ∧ (q : ℝ) < (r : ℝ) ∧ M < Y (q : ℝ) ω := by
      rw [ae_iff]
      exact (measure_compl (measurableSet_forall_exists_rat_gt (fun q ↦ hmY q) (p : ℝ) (r : ℝ))
        (measure_ne_top _ _)).trans <| by rw [hpos hprR, measure_univ, tsub_self]
    have hn : ∀ᵐ ω ∂gaussMeasure, ∀ M : ℝ, ∃ q : ℚ,
        (p : ℝ) < (q : ℝ) ∧ (q : ℝ) < (r : ℝ) ∧ Y (q : ℝ) ω < -M := by
      rw [ae_iff]
      exact (measure_compl (measurableSet_forall_exists_rat_lt (fun q ↦ hmY q) (p : ℝ) (r : ℝ))
        (measure_ne_top _ _)).trans <| by rw [hneg hprR, measure_univ, tsub_self]
    exact hp.and hn
  filter_upwards [hae_pair] with ω hω a b hab M
  obtain ⟨p, hap, hpb⟩ := exists_rat_btwn hab
  obtain ⟨r, hpr, hrb⟩ := exists_rat_btwn hpb
  obtain ⟨hpo, hne⟩ := hω ⟨(p, r), Rat.cast_lt.mp hpr⟩
  obtain ⟨q₁, hq₁a, hq₁b, hq₁M⟩ := hpo M
  obtain ⟨q₂, hq₂a, hq₂b, hq₂M⟩ := hne M
  exact ⟨⟨q₁, hap.trans hq₁a, hq₁b.trans hrb, hq₁M⟩,
    ⟨q₂, hap.trans hq₂a, hq₂b.trans hrb, hq₂M⟩,
    ⟨q₁, hap.trans hq₁a, hq₁b.trans hrb, hq₁M.trans_le (le_abs_self _)⟩⟩

private lemma ae_not_continuousOn_of_rat_norm_unbounded {E : Type*} [NormedAddCommGroup E]
    (F : ℝ → GaussOmega → E)
    (hunb : ∀ᵐ ω ∂gaussMeasure, ∀ a b : ℝ, a < b → ∀ M : ℝ,
      ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ M < ‖F (q : ℝ) ω‖) :
    ∀ᵐ ω ∂gaussMeasure, ∀ a b : ℝ, a < b →
      ¬ ContinuousOn (fun t : ℝ ↦ F t ω) (Set.Icc a b) := by
  filter_upwards [hunb] with ω hω a b hab hcont
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  obtain ⟨q, hqa, hqb, hqM⟩ := hω a b hab M
  exact absurd (hqM.trans_le (hM (q : ℝ) ⟨hqa.le, hqb.le⟩)) (lt_irrefl M)

private lemma ae_not_continuousOn_Ioo_of_not_Icc {E : Type*} [TopologicalSpace E]
    (F : ℝ → GaussOmega → E)
    (hnot : ∀ᵐ ω ∂gaussMeasure, ∀ a b : ℝ, a < b →
      ¬ ContinuousOn (fun t : ℝ ↦ F t ω) (Set.Icc a b)) :
    ∀ᵐ ω ∂gaussMeasure, ∀ a b : ℝ, a < b →
      ¬ ContinuousOn (fun t : ℝ ↦ F t ω) (Set.Ioo a b) := by
  filter_upwards [hnot] with ω hω a b hab hcont
  let a' : ℝ := a + (b - a) / 4
  let b' : ℝ := b - (b - a) / 4
  exact hω a' b' (by dsimp [a', b']; linarith) <| hcont.mono fun t ht ↦ by
    dsimp [a', b'] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma ae_forall_not_continuousAt_of_rat_norm_unbounded {E : Type*} [NormedAddCommGroup E]
    (F : ℝ → GaussOmega → E)
    (hunb : ∀ᵐ ω ∂gaussMeasure, ∀ a b : ℝ, a < b → ∀ M : ℝ,
      ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ M < ‖F (q : ℝ) ω‖) :
    ∀ᵐ ω ∂gaussMeasure, ∀ t₀ : ℝ, ¬ ContinuousAt (fun t : ℝ ↦ F t ω) t₀ := by
  filter_upwards [hunb] with ω hω t₀ hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  obtain ⟨q, hqa, hqb, hqM⟩ := hω (t₀ - δ) (t₀ + δ) (by linarith) (‖F t₀ ω‖ + 1)
  have hdist : dist (q : ℝ) t₀ < δ := by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have h1 : ‖F (q : ℝ) ω - F t₀ ω‖ < 1 := by simpa [dist_eq_norm] using hball hdist
  have h2 : ‖F (q : ℝ) ω‖ - ‖F t₀ ω‖ ≤ ‖F (q : ℝ) ω - F t₀ ω‖ := norm_sub_norm_le _ _
  linarith

private lemma ae_not_continuous_of_not_Icc {E : Type*} [TopologicalSpace E]
    (F : ℝ → GaussOmega → E)
    (hnot : ∀ᵐ ω ∂gaussMeasure, ∀ a b : ℝ, a < b →
      ¬ ContinuousOn (fun t : ℝ ↦ F t ω) (Set.Icc a b)) :
    ∀ᵐ ω ∂gaussMeasure, ¬ Continuous (fun t : ℝ ↦ F t ω) := by
  filter_upwards [hnot] with ω hω hcont
  exact hω 0 1 zero_lt_one hcont.continuousOn

end SharedCores

section NuDiscontinuity

private noncomputable def nuTailPartialSum (Δ : ℝ) (q : ℚ) (m N : ℕ) (ω : GaussOmega) : ℝ :=
  ∑ k ∈ Finset.Icc (m + 1) N, nuCosCoeff Δ q k.toPNat' * symGauss k.toPNat' ω

private lemma nuTailPartialSum_tendsto_symGaussTail {Δ : ℝ} {q : ℚ} {ω : GaussOmega}
    (hconv : Tendsto (fun N : ℕ ↦ nuPartialSum Δ (q : ℝ) N ω) atTop
      (𝓝 (nuProcess Δ (q : ℝ) ω))) (m : ℕ) :
    Tendsto (fun N : ℕ ↦ nuTailPartialSum Δ q m N ω) atTop
      (𝓝 (symGaussTail (nuCosCoeff Δ q) m ω)) ∧
    (nuProcess Δ (q : ℝ) ω).re =
      Real.sqrt 2 * (∑ k ∈ Finset.Icc 1 m, nuCosCoeff Δ q k.toPNat' * symGauss k.toPNat' ω +
        symGaussTail (nuCosCoeff Δ q) m ω) := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hdiv : Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.Icc 1 N, nuCosCoeff Δ q k.toPNat' * symGauss k.toPNat' ω)
      atTop (𝓝 ((nuProcess Δ (q : ℝ) ω).re / Real.sqrt 2)) := by
    have h_eq : (fun N : ℕ ↦
        ∑ k ∈ Finset.Icc 1 N, nuCosCoeff Δ q k.toPNat' * symGauss k.toPNat' ω) =
        fun N ↦ (Real.sqrt 2)⁻¹ * (nuPartialSum Δ (q : ℝ) N ω).re := by
      ext N; rw [nuPartialSum_re]
      have h_sum_eq : ∑ k ∈ Finset.Icc 1 N, nuCosCoeff Δ q k.toPNat' * symGauss k.toPNat' ω =
          ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-Δ) * symGauss k.toPNat' ω *
            Real.cos (superlacunarFreqReal k * (q : ℝ)) :=
        Finset.sum_congr rfl fun k hk ↦ by
          simp only [nuCosCoeff, coe_toPNat'_of_pos (Finset.mem_Icc.mp hk).1]
          ring
      rw [h_sum_eq, ← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
    rw [h_eq, div_eq_inv_mul]
    exact tendsto_const_nhds.mul ((Complex.continuous_re.tendsto _).comp hconv)
  have hsplit : ∀ᶠ N in atTop,
      (∑ k ∈ Finset.Icc 1 N, nuCosCoeff Δ q k.toPNat' * symGauss k.toPNat' ω) -
        ∑ k ∈ Finset.Icc 1 m, nuCosCoeff Δ q k.toPNat' * symGauss k.toPNat' ω =
        nuTailPartialSum Δ q m N ω := by
    rw [eventually_atTop]
    refine ⟨m, fun N hN ↦ ?_⟩
    rw [show Finset.Icc 1 N = Finset.Icc 1 m ∪ Finset.Icc (m + 1) N from by
        ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega), nuTailPartialSum]
    ring
  have htail_lim := (hdiv.sub_const _).congr' hsplit
  have htail_eq : symGaussTail (nuCosCoeff Δ q) m ω =
      (nuProcess Δ (q : ℝ) ω).re / Real.sqrt 2 -
        ∑ k ∈ Finset.Icc 1 m, nuCosCoeff Δ q k.toPNat' * symGauss k.toPNat' ω := by
    rw [symGaussTail_def]; exact htail_lim.limUnder_eq
  refine ⟨by rwa [htail_eq], ?_⟩
  rw [htail_eq]; field_simp [hsqrt_pos.ne']; ring

private lemma nuPartialSum_negOmega (Δ t : ℝ) (N : ℕ) (ω : GaussOmega) :
    nuPartialSum Δ t N (negOmega ω) = -nuPartialSum Δ t N ω := by
  simp only [nuPartialSum_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k = 0
  · subst hk; simp [kappaInt_zero]
  · simp [kappaInt_of_ne_zero hk, negOmega_apply]

private lemma ae_nuProcess_re_negOmega {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    ∀ᵐ ω ∂gaussMeasure, ∀ q : ℚ,
      (nuProcess Δ (q : ℝ) (negOmega ω)).re = -(nuProcess Δ (q : ℝ) ω).re := by
  have h1 := ae_tendsto_nuProcess_of_rat hΔ
  filter_upwards [h1, measurePreserving_negOmega.quasiMeasurePreserving.ae h1] with ω ha hb q
  have hlim : Tendsto (fun N : ℕ ↦ nuPartialSum Δ (q : ℝ) N (negOmega ω)) atTop
      (𝓝 (-nuProcess Δ (q : ℝ) ω)) := by
    simpa only [nuPartialSum_negOmega] using (ha q).neg
  rw [tendsto_nhds_unique (hb q) hlim, Complex.neg_re]

/-- For $1/2 < \Delta \le 1$, any nonempty open interval $(a, b)$, and any threshold
$M \in \mathbb{R}$, with probability at least $1/2$ there exists a rational $q \in (a, b)$ with
$\mathrm{Re}\,\nu_\Delta(q) > M$. -/
theorem measure_exists_rat_nuProcess_re_gt_ge_half {Δ : ℝ} (hΔ1 : 1 / 2 < Δ) (hΔ2 : Δ ≤ 1)
    {a b : ℝ} (hab : a < b) (M : ℝ) :
    (1 / 2 : ℝ≥0∞) ≤ gaussMeasure
      {ω : GaussOmega | ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ M < (nuProcess Δ (q : ℝ) ω).re} := by
  refine measure_exists_rat_gt_ge_half_core Δ hab M (fun q ω ↦ (nuProcess Δ (q : ℝ) ω).re)
    symGauss measurable_symGauss (fun q N ↦ symGaussTail (nuCosCoeff Δ q) N) (fun q N ↦ ?_)
    {ω : GaussOmega | ∀ q : ℚ,
      Tendsto (fun N : ℕ ↦ nuPartialSum Δ (q : ℝ) N ω) atTop (𝓝 (nuProcess Δ (q : ℝ) ω))}
    (ae_tendsto_nuProcess_of_rat hΔ1)
    (fun ω hω q N ↦ (nuTailPartialSum_tendsto_symGaussTail (hω q) N).2)
    (ae_tendsto_sum_rpow_mul_abs_symGauss hΔ2)
    (fun N q _ hA ↦ measure_inter_nonneg_tail_ge_half (summable_nuCosCoeff_sq hΔ1 q) N hA)
  exact (StronglyMeasurable.limUnder fun _ ↦ Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
    (measurable_const.mul (measurable_symGauss k.toPNat')).stronglyMeasurable).measurable

/-- For $1/2 < \Delta \le 1$, any nonempty open interval $(a, b)$, and any threshold
$M \in \mathbb{R}$, with probability at least $1/2$ there exists a rational $q \in (a, b)$ with
$\mathrm{Re}\,\nu_\Delta(q) < -M$. -/
theorem measure_exists_rat_nuProcess_re_lt_ge_half {Δ : ℝ} (hΔ1 : 1 / 2 < Δ) (hΔ2 : Δ ≤ 1)
    {a b : ℝ} (hab : a < b) (M : ℝ) :
    (1 / 2 : ℝ≥0∞) ≤ gaussMeasure
      {ω : GaussOmega | ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ (nuProcess Δ (q : ℝ) ω).re < -M} :=
  measure_exists_rat_lt_ge_half_of_negOmega (Y := fun t ω ↦ (nuProcess Δ t ω).re)
    (fun q ↦ Complex.continuous_re.measurable.comp (measurable_nuProcess Δ (q : ℝ)))
    (ae_nuProcess_re_negOmega hΔ1)
    (measure_exists_rat_nuProcess_re_gt_ge_half hΔ1 hΔ2 hab M)

private lemma nuTailPartialSum_eq_sum_kappa (Δ : ℝ) (q : ℚ) (m N : ℕ) (ω : GaussOmega) :
    nuTailPartialSum Δ q m N ω = ∑ k ∈ Finset.Icc (m + 1) N,
      (nuCosCoeff Δ q k.toPNat' / Real.sqrt 2 * kappa (posNz k.toPNat') ω +
        nuCosCoeff Δ q k.toPNat' / Real.sqrt 2 * kappa (negNz k.toPNat') ω) := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsq : Real.sqrt 2 ≠ 0 := by positivity
  have h1 := congrArg (fun x ↦ nuCosCoeff Δ q k.toPNat' / Real.sqrt 2 * x)
    (kappa_pos_add_neg_eq_sqrt_two_mul_symGauss k.toPNat' ω)
  rw [← mul_assoc, div_mul_cancel₀ _ hsq] at h1
  linarith

/-- For $1/2 < \Delta \le 1$ and any nonempty open interval $(a, b)$, almost surely
$\mathrm{Re}\,\nu_\Delta$ is unbounded above on $\mathbb{Q} \cap (a, b)$. -/
theorem measure_forall_exists_rat_nuProcess_re_gt_eq_one {Δ : ℝ} (hΔ1 : 1 / 2 < Δ) (hΔ2 : Δ ≤ 1)
    {a b : ℝ} (hab : a < b) :
    gaussMeasure {ω : GaussOmega | ∀ M : ℝ, ∃ q : ℚ,
      a < (q : ℝ) ∧ (q : ℝ) < b ∧ M < (nuProcess Δ (q : ℝ) ω).re} = 1 := by
  have hmeas_nu := measurableSet_tailUnbounded_pairSigma_of_coeffs
    (fun q k ↦ nuCosCoeff Δ q k / Real.sqrt 2) (fun q k ↦ nuCosCoeff Δ q k / Real.sqrt 2) a b
  simp_rw [← nuTailPartialSum_eq_sum_kappa] at hmeas_nu
  refine measure_forall_exists_rat_gt_eq_one_core
    (fun q ω ↦ (nuProcess Δ (q : ℝ) ω).re)
    (fun q ↦ Complex.continuous_re.measurable.comp (measurable_nuProcess Δ (q : ℝ)))
    (nuTailPartialSum Δ)
    (fun m ω ↦ ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ (-Δ) * |symGauss k.toPNat' ω|)
    (fun M ↦ measure_exists_rat_nuProcess_re_gt_ge_half hΔ1 hΔ2 hab (M : ℝ)) hmeas_nu ?_
  filter_upwards [ae_tendsto_nuProcess_of_rat hΔ1] with ω hω m q
  obtain ⟨h_lim, h_id⟩ := nuTailPartialSum_tendsto_symGaussTail (hω q) m
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  refine ⟨symGaussTail (nuCosCoeff Δ q) m ω, h_lim, ?_⟩
  rw [show (nuProcess Δ (q : ℝ) ω).re / Real.sqrt 2 - symGaussTail (nuCosCoeff Δ q) m ω =
      ∑ k ∈ Finset.Icc 1 m, nuCosCoeff Δ q k.toPNat' * symGauss k.toPNat' ω from by
    rw [h_id, mul_div_cancel_left₀ _ hsqrt_pos.ne']; ring]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hkn : (k.toPNat' : ℕ) = k :=
    coe_toPNat'_of_pos (by have := (Finset.mem_Icc.mp hk).1; omega)
  simp only [nuCosCoeff, hkn, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by simpa using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- For $1/2 < \Delta \le 1$ and any nonempty open interval $(a, b)$, almost surely
$\mathrm{Re}\,\nu_\Delta$ is unbounded below on $\mathbb{Q} \cap (a, b)$. -/
theorem measure_forall_exists_rat_nuProcess_re_lt_eq_one {Δ : ℝ} (hΔ1 : 1 / 2 < Δ) (hΔ2 : Δ ≤ 1)
    {a b : ℝ} (hab : a < b) :
    gaussMeasure {ω : GaussOmega | ∀ M : ℝ, ∃ q : ℚ,
      a < (q : ℝ) ∧ (q : ℝ) < b ∧ (nuProcess Δ (q : ℝ) ω).re < -M} = 1 :=
  measure_forall_exists_rat_lt_eq_one_of_negOmega (Y := fun t ω ↦ (nuProcess Δ t ω).re)
    (fun q ↦ Complex.continuous_re.measurable.comp (measurable_nuProcess Δ (q : ℝ)))
    (ae_nuProcess_re_negOmega hΔ1)
    (measure_forall_exists_rat_nuProcess_re_gt_eq_one hΔ1 hΔ2 hab)

/-- Almost-sure simultaneous unboundedness of `nuProcess Δ` (positive real part, negative real part,
and norm) on every nonempty open interval $(a, b) \subseteq \mathbb{R}$ for $1/2 < \Delta \le 1$. -/
theorem ae_forall_rat_interval_unbounded_nuProcess {Δ : ℝ} (hΔ1 : 1 / 2 < Δ) (hΔ2 : Δ ≤ 1) :
    ∀ᵐ ω ∂gaussMeasure, ∀ a b : ℝ, a < b → ∀ M : ℝ,
      (∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ M < (nuProcess Δ (q : ℝ) ω).re) ∧
      (∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ (nuProcess Δ (q : ℝ) ω).re < -M) ∧
      (∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ M < ‖nuProcess Δ (q : ℝ) ω‖) := by
  have hcore := ae_forall_rat_interval_unbounded_real_core (Y := fun t ω ↦ (nuProcess Δ t ω).re)
    (fun q ↦ Complex.continuous_re.measurable.comp (measurable_nuProcess Δ (q : ℝ)))
    (fun hab ↦ measure_forall_exists_rat_nuProcess_re_gt_eq_one hΔ1 hΔ2 hab)
    (fun hab ↦ measure_forall_exists_rat_nuProcess_re_lt_eq_one hΔ1 hΔ2 hab)
  filter_upwards [hcore] with ω hω a b hab M
  obtain ⟨⟨q₁, h1a, h1b, h1M⟩, ⟨q₂, h2a, h2b, h2M⟩, _⟩ := hω a b hab M
  exact ⟨⟨q₁, h1a, h1b, h1M⟩, ⟨q₂, h2a, h2b, h2M⟩,
    ⟨q₁, h1a, h1b, h1M.trans_le (Complex.re_le_norm (nuProcess Δ (q₁ : ℝ) ω))⟩⟩

/-- Almost-sure sample-path discontinuity of `nuProcess Δ` on every nondegenerate closed interval
$[a, b]$ for $1/2 < \Delta \le 1$. -/
theorem ae_not_continuousOn_nuProcess {Δ : ℝ} (hΔ1 : 1 / 2 < Δ) (hΔ2 : Δ ≤ 1) :
    ∀ᵐ ω ∂gaussMeasure, ∀ a b : ℝ, a < b →
      ¬ ContinuousOn (fun t : ℝ ↦ nuProcess Δ t ω) (Set.Icc a b) :=
  ae_not_continuousOn_of_rat_norm_unbounded (nuProcess Δ) <|
    (ae_forall_rat_interval_unbounded_nuProcess hΔ1 hΔ2).mono fun _ hω a b hab M ↦
      (hω a b hab M).2.2

/-- Almost-sure sample-path discontinuity of `nuProcess Δ` on every nonempty open interval
$(a, b)$ for $1/2 < \Delta \le 1$. -/
theorem ae_not_continuousOn_Ioo_nuProcess {Δ : ℝ} (hΔ1 : 1 / 2 < Δ) (hΔ2 : Δ ≤ 1) :
    ∀ᵐ ω ∂gaussMeasure, ∀ a b : ℝ, a < b →
      ¬ ContinuousOn (fun t : ℝ ↦ nuProcess Δ t ω) (Set.Ioo a b) :=
  ae_not_continuousOn_Ioo_of_not_Icc (nuProcess Δ) (ae_not_continuousOn_nuProcess hΔ1 hΔ2)

/-- Almost-sure nowhere continuity of sample paths of `nuProcess Δ` for $1/2 < \Delta \le 1$. -/
theorem ae_forall_not_continuousAt_nuProcess {Δ : ℝ} (hΔ1 : 1 / 2 < Δ) (hΔ2 : Δ ≤ 1) :
    ∀ᵐ ω ∂gaussMeasure, ∀ t₀ : ℝ, ¬ ContinuousAt (fun t : ℝ ↦ nuProcess Δ t ω) t₀ :=
  ae_forall_not_continuousAt_of_rat_norm_unbounded (nuProcess Δ) <|
    (ae_forall_rat_interval_unbounded_nuProcess hΔ1 hΔ2).mono fun _ hω a b hab M ↦
      (hω a b hab M).2.2

/-- Almost surely the sample path of `nuProcess Δ` is not globally continuous for
$1/2 < \Delta \le 1$. -/
theorem ae_not_continuous_nuProcess {Δ : ℝ} (hΔ1 : 1 / 2 < Δ) (hΔ2 : Δ ≤ 1) :
    ∀ᵐ ω ∂gaussMeasure, ¬ Continuous (fun t : ℝ ↦ nuProcess Δ t ω) :=
  ae_not_continuous_of_not_Icc (nuProcess Δ) (ae_not_continuousOn_nuProcess hΔ1 hΔ2)

end NuDiscontinuity

section RealNuDiscontinuity

private noncomputable def nuSinCoeff (Δ : ℝ) (q : ℚ) (k : ℕ+) : ℝ :=
  (k : ℝ) ^ (-Δ) * Real.sin (superlacunarFreqReal k * (q : ℝ))

private noncomputable def realRemPartialSum (Δ : ℝ) (q : ℚ) (N M : ℕ) (ω : GaussOmega) : ℝ :=
  (∑ k ∈ Finset.Icc (N + 1) M, nuCosCoeff Δ q k.toPNat' * kappa (posNz k.toPNat') ω) +
    (∑ k ∈ Finset.Icc 1 M, nuSinCoeff Δ q k.toPNat' * kappa (negNz k.toPNat') ω)

private noncomputable def realRemTail (Δ : ℝ) (q : ℚ) (N : ℕ) (ω : GaussOmega) : ℝ :=
  limUnder atTop (fun M : ℕ ↦ realRemPartialSum Δ q N M ω)

private noncomputable def realTailPartialSum (Δ : ℝ) (q : ℚ) (m N : ℕ) (ω : GaussOmega) : ℝ :=
  ∑ k ∈ Finset.Icc (m + 1) N,
    (nuCosCoeff Δ q k.toPNat' * kappa (posNz k.toPNat') ω +
      nuSinCoeff Δ q k.toPNat' * kappa (negNz k.toPNat') ω)

private lemma measurable_realRemPartialSum (Δ : ℝ) (q : ℚ) (N M : ℕ) :
    Measurable (realRemPartialSum Δ q N M) := by
  unfold realRemPartialSum nuCosCoeff nuSinCoeff
  exact (Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul (measurable_kappa _)).add
    (Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul (measurable_kappa _))

private lemma measurable_realRemTail (Δ : ℝ) (q : ℚ) (N : ℕ) :
    Measurable (realRemTail Δ q N) :=
  (StronglyMeasurable.limUnder fun M ↦
    (measurable_realRemPartialSum Δ q N M).stronglyMeasurable).measurable

private lemma map_symGauss_eq_map_posKappa :
    gaussMeasure.map (fun ω (k : ℕ+) ↦ symGauss k ω) =
      gaussMeasure.map (fun ω (k : ℕ+) ↦ kappa (posNz k) ω) := by
  have hs : HasLaw (fun ω (k : ℕ+) ↦ symGauss k ω)
      (Measure.infinitePi (fun _ : ℕ+ ↦ gaussianReal 0 1)) gaussMeasure :=
    iIndepFun_symGauss.hasLaw_infinitePi hasLaw_symGauss
      (measurable_pi_iff.mpr fun k ↦ measurable_symGauss k).aemeasurable
  have hpos_inj : Function.Injective posNz := fun k₁ k₂ h ↦ by
    have h1 := congrArg (fun z : NzInt ↦ (z : ℤ)) h
    rw [posNz_coe, posNz_coe] at h1
    exact PNat.coe_injective (Int.ofNat.inj h1)
  have hp : HasLaw (fun ω (k : ℕ+) ↦ kappa (posNz k) ω)
      (Measure.infinitePi (fun _ : ℕ+ ↦ gaussianReal 0 1)) gaussMeasure :=
    (iIndepFun_kappa.precomp hpos_inj).hasLaw_infinitePi (fun k ↦ hasLaw_kappa (posNz k))
      (measurable_pi_iff.mpr fun k ↦ measurable_kappa (posNz k)).aemeasurable
  exact hs.map_eq.trans hp.map_eq.symm

private lemma ae_tendsto_sum_rpow_mul_abs_posKappa {Δ : ℝ} (hΔ : Δ ≤ 1) (k₀ : ℕ+) :
    ∀ᵐ ω ∂gaussMeasure, Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (k₀ : ℕ) N, (k : ℝ) ^ (-Δ) * |kappa (posNz k.toPNat') ω|)
      atTop atTop := by
  let S : Set (ℕ+ → ℝ) := {x | Tendsto
    (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (k₀ : ℕ) N, (k : ℝ) ^ (-Δ) * |x k.toPNat'|) atTop atTop}
  have hS_eq : S = ⋂ M : ℕ, ⋃ K : ℕ, ⋂ N : {N : ℕ // K ≤ N},
      {x : ℕ+ → ℝ | (M : ℝ) ≤ ∑ k ∈ Finset.Icc (k₀ : ℕ) N.1, (k : ℝ) ^ (-Δ) * |x k.toPNat'|} := by
    ext x; simp only [S, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.forall,
      tendsto_atTop_atTop]
    refine ⟨fun h M ↦ h (M : ℝ), fun h b ↦ ?_⟩
    obtain ⟨M, hM⟩ := exists_nat_ge b; obtain ⟨K, hK⟩ := h M
    exact ⟨K, fun N hN ↦ hM.trans (hK N hN)⟩
  have hS_meas : MeasurableSet S := hS_eq ▸ MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion
    fun _ ↦ MeasurableSet.iInter fun _ ↦ measurableSet_le measurable_const
      (Finset.measurable_sum _ fun _ _ ↦
        measurable_const.mul (continuous_abs.measurable.comp (measurable_pi_apply _)))
  rw [ae_iff]
  change gaussMeasure ((fun ω (k : ℕ+) ↦ kappa (posNz k) ω) ⁻¹' Sᶜ) = 0
  rw [← Measure.map_apply (measurable_pi_iff.mpr fun k ↦ measurable_kappa (posNz k)) hS_meas.compl,
    ← map_symGauss_eq_map_posKappa,
    Measure.map_apply (measurable_pi_iff.mpr fun k ↦ measurable_symGauss k) hS_meas.compl]
  exact ae_iff.mp (ae_tendsto_sum_rpow_mul_abs_symGauss hΔ k₀)

private lemma realNuPartialSum_div_sqrt_two (Δ : ℝ) (q : ℚ) (M : ℕ) (ω : GaussOmega) :
    realNuPartialSum Δ (q : ℝ) M ω / Real.sqrt 2 =
      ∑ k ∈ Finset.Icc 1 M,
        (nuCosCoeff Δ q k.toPNat' * kappa (posNz k.toPNat') ω +
          nuSinCoeff Δ q k.toPNat' * kappa (negNz k.toPNat') ω) := by
  have hsq : Real.sqrt 2 ≠ 0 := by positivity
  rw [realNuPartialSum_def, mul_div_cancel_left₀ _ hsq]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_pos : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
  have hkn : (k.toPNat' : ℕ) = k := coe_toPNat'_of_pos hk_pos
  simp only [nuCosCoeff, nuSinCoeff, kappaInt_nat_eq_posNz hk_pos, kappaInt_neg_nat_eq_negNz hk_pos,
    superlacunarNuFreq_nat hk_pos, Int.cast_natCast, superlacunarFreqReal_eq_natCast, hkn]
  ring

private lemma realNuProcess_eq_sum_add_realRemTail {Δ : ℝ} {q : ℚ} {ω : GaussOmega}
    (hconv : Tendsto (fun M : ℕ ↦ realNuPartialSum Δ (q : ℝ) M ω) atTop
      (𝓝 (realNuProcess Δ (q : ℝ) ω))) (N : ℕ) :
    realNuProcess Δ (q : ℝ) ω = Real.sqrt 2 *
      (∑ k ∈ Finset.Icc 1 N, nuCosCoeff Δ q k.toPNat' * kappa (posNz k.toPNat') ω +
        realRemTail Δ q N ω) := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hsplit : ∀ᶠ M in atTop, realNuPartialSum Δ (q : ℝ) M ω / Real.sqrt 2 -
      ∑ k ∈ Finset.Icc 1 N, nuCosCoeff Δ q k.toPNat' * kappa (posNz k.toPNat') ω =
      realRemPartialSum Δ q N M ω := by
    rw [eventually_atTop]
    refine ⟨N, fun M hM ↦ ?_⟩
    have hsum_split :
        ∑ k ∈ Finset.Icc 1 M, nuCosCoeff Δ q k.toPNat' * kappa (posNz k.toPNat') ω =
          ∑ k ∈ Finset.Icc 1 N, nuCosCoeff Δ q k.toPNat' * kappa (posNz k.toPNat') ω +
          ∑ k ∈ Finset.Icc (N + 1) M, nuCosCoeff Δ q k.toPNat' * kappa (posNz k.toPNat') ω := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
          simp only [Finset.mem_Icc] at h1 h2; omega),
        show Finset.Icc 1 N ∪ Finset.Icc (N + 1) M = Finset.Icc 1 M from by
          ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega]
    rw [realNuPartialSum_div_sqrt_two, Finset.sum_add_distrib, hsum_split, realRemPartialSum]
    ring
  have htail_eq : realRemTail Δ q N ω = realNuProcess Δ (q : ℝ) ω / Real.sqrt 2 -
      ∑ k ∈ Finset.Icc 1 N, nuCosCoeff Δ q k.toPNat' * kappa (posNz k.toPNat') ω := by
    rw [realRemTail]
    exact ((hconv.div_const (Real.sqrt 2)).sub_const _).congr' hsplit |>.limUnder_eq
  rw [htail_eq]; field_simp [hsqrt_pos.ne']; ring

private lemma realNuPartialSum_negOmega (Δ t : ℝ) (N : ℕ) (ω : GaussOmega) :
    realNuPartialSum Δ t N (negOmega ω) = -realNuPartialSum Δ t N ω := by
  rw [realNuPartialSum_def, realNuPartialSum_def, ← mul_neg, ← Finset.sum_neg_distrib]
  refine congrArg (Real.sqrt 2 * ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hk_pos : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
  simp only [kappaInt_nat_eq_posNz hk_pos, kappaInt_neg_nat_eq_negNz hk_pos,
    kappa_apply, negOmega_apply]
  ring

private lemma ae_realNuProcess_negOmega {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    ∀ᵐ ω ∂gaussMeasure, ∀ q : ℚ,
      realNuProcess Δ (q : ℝ) (negOmega ω) = -realNuProcess Δ (q : ℝ) ω := by
  have h1 := ae_tendsto_realNuProcess_of_rat hΔ
  filter_upwards [h1, measurePreserving_negOmega.quasiMeasurePreserving.ae h1] with ω ha hb q
  have hlim : Tendsto (fun N : ℕ ↦ realNuPartialSum Δ (q : ℝ) N (negOmega ω)) atTop
      (𝓝 (-realNuProcess Δ (q : ℝ) ω)) := by
    simpa only [realNuPartialSum_negOmega] using (ha q).neg
  exact tendsto_nhds_unique (hb q) hlim

private lemma measure_inter_nonneg_realRemTail_ge_half {Δ : ℝ} (hΔ : 1 / 2 < Δ)
    (N : ℕ) (q : ℚ) {A : Set GaussOmega}
    (hA : MeasurableSet[MeasurableSpace.comap
      (fun ω (i : {i : ℕ+ // (i : ℕ) ≤ N}) ↦ kappa (posNz i.1) ω) inferInstance] A) :
    (1 / 2 : ℝ≥0∞) * gaussMeasure A ≤
      gaussMeasure (A ∩ {ω : GaussOmega | 0 ≤ realRemTail Δ q N ω}) := by
  let S : Set NzInt := {i : NzInt | ∃ k : ℕ+, (k : ℕ) ≤ N ∧ i = posNz k}
  let T : Set NzInt := Sᶜ
  have hind_set := iIndepFun_kappa.indepFun_set S T disjoint_compl_right measurable_kappa
  rw [IndepFun_iff_Indep] at hind_set
  have hle_left : MeasurableSpace.comap
      (fun ω (i : {i : ℕ+ // (i : ℕ) ≤ N}) ↦ kappa (posNz i.1) ω) inferInstance ≤
      MeasurableSpace.comap (fun ω (i : S) ↦ kappa i.1 ω) inferInstance := by
    let mS := MeasurableSpace.comap (fun ω (i : S) ↦ kappa i.1 ω) inferInstance
    have hm_S : @Measurable GaussOmega (S → ℝ) mS inferInstance (fun ω (i : S) ↦ kappa i.1 ω) :=
      @measurable_iff_comap_le GaussOmega (S → ℝ) mS inferInstance _ |>.mpr le_rfl
    have hm_pre : @Measurable GaussOmega ({i : ℕ+ // (i : ℕ) ≤ N} → ℝ) mS inferInstance
        (fun ω (i : {i : ℕ+ // (i : ℕ) ≤ N}) ↦ kappa (posNz i.1) ω) :=
      measurable_pi_iff.mpr fun i ↦ by
        have h_eq : (fun ω ↦ kappa (posNz i.1) ω) =
            (fun x : S → ℝ ↦ x ⟨posNz i.1, ⟨i.1, i.2, rfl⟩⟩) ∘ (fun ω (j : S) ↦ kappa j.1 ω) :=
          rfl
        exact h_eq ▸ (measurable_pi_apply _).comp hm_S
    exact fun _ ⟨_, hu, hs⟩ ↦ hs ▸ hm_pre hu
  have hle_right : MeasurableSpace.comap (realRemTail Δ q N) inferInstance ≤
      MeasurableSpace.comap (fun ω (i : T) ↦ kappa i.1 ω) inferInstance := by
    let mT := MeasurableSpace.comap (fun ω (i : T) ↦ kappa i.1 ω) inferInstance
    have hm_T : @Measurable GaussOmega (T → ℝ) mT inferInstance (fun ω (i : T) ↦ kappa i.1 ω) :=
      @measurable_iff_comap_le GaussOmega (T → ℝ) mT inferInstance _ |>.mpr le_rfl
    have hm_coord : ∀ i ∈ T, Measurable[mT] (fun ω ↦ kappa i ω) := fun i hi ↦ by
      have h_eq : (fun ω ↦ kappa i ω) =
          (fun x : T → ℝ ↦ x ⟨i, hi⟩) ∘ (fun ω (j : T) ↦ kappa j.1 ω) := rfl
      exact h_eq ▸ (measurable_pi_apply _).comp hm_T
    have hsm : ∀ M : ℕ, StronglyMeasurable[mT] (realRemPartialSum Δ q N M) := fun M ↦
      (Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ by
        have hmem : posNz k.toPNat' ∈ T := by
          rintro ⟨j, hj, heq⟩
          have hkj : (k.toPNat' : ℕ) = (j : ℕ) := Int.ofNat.inj (congrArg Subtype.val heq)
          have := (Finset.mem_Icc.mp hk).1
          have hkn : (k.toPNat' : ℕ) = k := coe_toPNat'_of_pos (by omega)
          omega
        exact (measurable_const.mul (hm_coord _ hmem)).stronglyMeasurable).add
      (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ by
        have hmem : negNz k.toPNat' ∈ T := by
          rintro ⟨j, _, heq⟩
          have heq' : -((k.toPNat' : ℕ) : ℤ) = (j : ℤ) := congrArg Subtype.val heq
          have hk_pos : (0 : ℤ) < (k.toPNat' : ℕ) := Int.natCast_pos.mpr k.toPNat'.pos
          have hj_pos : (0 : ℤ) < (j : ℕ) := Int.natCast_pos.mpr j.pos
          omega
        exact (measurable_const.mul (hm_coord _ hmem)).stronglyMeasurable)
    exact measurable_iff_comap_le.mp (StronglyMeasurable.limUnder hsm).measurable
  have hind := (indep_of_indep_of_le_right (indep_of_indep_of_le_left hind_set hle_left)
    hle_right).indepSet_of_measurableSet hA ⟨Set.Ici 0, measurableSet_Ici, rfl⟩
  rw [show {ω : GaussOmega | 0 ≤ realRemTail Δ q N ω} = realRemTail Δ q N ⁻¹' Set.Ici 0 from rfl,
    hind.measure_inter_eq_mul, mul_comm]
  refine mul_le_mul_right ?_ (gaussMeasure A)
  refine measure_nonneg_ge_half_of_negOmega (realRemTail Δ q N) (measurable_realRemTail Δ q N) ?_
  have hae1 := ae_tendsto_realNuProcess_of_rat hΔ
  filter_upwards [hae1, measurePreserving_negOmega.quasiMeasurePreserving.ae hae1] with ω h1 h2
  have hid1 := realNuProcess_eq_sum_add_realRemTail (h1 q) N
  have hid2 := realNuProcess_eq_sum_add_realRemTail (h2 q) N
  have hneg_proc : realNuProcess Δ (q : ℝ) (negOmega ω) = -realNuProcess Δ (q : ℝ) ω :=
    tendsto_nhds_unique (h2 q) (by simpa only [realNuPartialSum_negOmega] using (h1 q).neg)
  have hneg_sum :
      ∑ k ∈ Finset.Icc 1 N, nuCosCoeff Δ q k.toPNat' * kappa (posNz k.toPNat') (negOmega ω) =
      -∑ k ∈ Finset.Icc 1 N, nuCosCoeff Δ q k.toPNat' * kappa (posNz k.toPNat') ω := by
    simp [negOmega_apply, Finset.sum_neg_distrib]
  rw [hid1, hid2, hneg_sum] at hneg_proc
  have hsq : (0 : ℝ) < Real.sqrt 2 := by positivity
  nlinarith

/-- For $1/2 < \Delta \le 1$, any nonempty open interval $(a, b)$, and any threshold
$M \in \mathbb{R}$, with probability at least $1/2$ there exists a rational $q \in (a, b)$ with
`realNuProcess Δ q ω > M`. -/
theorem measure_exists_rat_realNuProcess_gt_ge_half {Δ : ℝ} (hΔ1 : 1 / 2 < Δ) (hΔ2 : Δ ≤ 1)
    {a b : ℝ} (hab : a < b) (M : ℝ) :
    (1 / 2 : ℝ≥0∞) ≤ gaussMeasure
      {ω : GaussOmega | ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ M < realNuProcess Δ (q : ℝ) ω} :=
  measure_exists_rat_gt_ge_half_core Δ hab M (fun q ω ↦ realNuProcess Δ (q : ℝ) ω)
    (fun k ω ↦ kappa (posNz k) ω) (fun _ ↦ measurable_kappa _)
    (fun q N ↦ realRemTail Δ q N) (fun q N ↦ measurable_realRemTail Δ q N)
    {ω : GaussOmega | ∀ q : ℚ,
      Tendsto (fun N : ℕ ↦ realNuPartialSum Δ (q : ℝ) N ω) atTop (𝓝 (realNuProcess Δ (q : ℝ) ω))}
    (ae_tendsto_realNuProcess_of_rat hΔ1)
    (fun _ hω q N ↦ realNuProcess_eq_sum_add_realRemTail (hω q) N)
    (ae_tendsto_sum_rpow_mul_abs_posKappa hΔ2)
    (fun N q _ hA ↦ measure_inter_nonneg_realRemTail_ge_half hΔ1 N q hA)

/-- For $1/2 < \Delta \le 1$, any nonempty open interval $(a, b)$, and any threshold
$M \in \mathbb{R}$, with probability at least $1/2$ there exists a rational $q \in (a, b)$ with
`realNuProcess Δ q ω < -M`. -/
theorem measure_exists_rat_realNuProcess_lt_ge_half {Δ : ℝ} (hΔ1 : 1 / 2 < Δ) (hΔ2 : Δ ≤ 1)
    {a b : ℝ} (hab : a < b) (M : ℝ) :
    (1 / 2 : ℝ≥0∞) ≤ gaussMeasure
      {ω : GaussOmega | ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ realNuProcess Δ (q : ℝ) ω < -M} :=
  measure_exists_rat_lt_ge_half_of_negOmega (Y := realNuProcess Δ)
    (fun q ↦ measurable_realNuProcess Δ (q : ℝ)) (ae_realNuProcess_negOmega hΔ1)
    (measure_exists_rat_realNuProcess_gt_ge_half hΔ1 hΔ2 hab M)

/-- For $1/2 < \Delta \le 1$ and any nonempty open interval $(a, b)$, almost surely
`realNuProcess Δ` is unbounded above on $\mathbb{Q} \cap (a, b)$. -/
theorem measure_forall_exists_rat_realNuProcess_gt_eq_one {Δ : ℝ} (hΔ1 : 1 / 2 < Δ) (hΔ2 : Δ ≤ 1)
    {a b : ℝ} (hab : a < b) :
    gaussMeasure {ω : GaussOmega | ∀ M : ℝ, ∃ q : ℚ,
      a < (q : ℝ) ∧ (q : ℝ) < b ∧ M < realNuProcess Δ (q : ℝ) ω} = 1 := by
  refine measure_forall_exists_rat_gt_eq_one_core
    (fun q ω ↦ realNuProcess Δ (q : ℝ) ω)
    (fun q ↦ measurable_realNuProcess Δ (q : ℝ))
    (realTailPartialSum Δ)
    (fun m ω ↦ ∑ k ∈ Finset.Icc 1 m,
      (k : ℝ) ^ (-Δ) * (|kappa (posNz k.toPNat') ω| + |kappa (negNz k.toPNat') ω|))
    (fun M ↦ measure_exists_rat_realNuProcess_gt_ge_half hΔ1 hΔ2 hab (M : ℝ))
    (measurableSet_tailUnbounded_pairSigma_of_coeffs (nuCosCoeff Δ) (nuSinCoeff Δ) a b) ?_
  filter_upwards [ae_tendsto_realNuProcess_of_rat hΔ1] with ω hω m q
  let head : ℝ := ∑ k ∈ Finset.Icc 1 m,
    (nuCosCoeff Δ q k.toPNat' * kappa (posNz k.toPNat') ω +
      nuSinCoeff Δ q k.toPNat' * kappa (negNz k.toPNat') ω)
  let L : ℝ := realNuProcess Δ (q : ℝ) ω / Real.sqrt 2 - head
  have hsplit : ∀ᶠ N in atTop,
      realNuPartialSum Δ (q : ℝ) N ω / Real.sqrt 2 - head = realTailPartialSum Δ q m N ω := by
    rw [eventually_atTop]
    refine ⟨m, fun N hN ↦ ?_⟩
    rw [realNuPartialSum_div_sqrt_two,
      show Finset.Icc 1 N = Finset.Icc 1 m ∪ Finset.Icc (m + 1) N from by
        ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega), realTailPartialSum]
    dsimp [head]; ring
  refine ⟨L, ((hω q).div_const (Real.sqrt 2)).sub_const head |>.congr' hsplit, ?_⟩
  rw [show realNuProcess Δ (q : ℝ) ω / Real.sqrt 2 - L = head from by dsimp [L]; ring]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hkn : (k.toPNat' : ℕ) = k :=
    coe_toPNat'_of_pos (by have := (Finset.mem_Icc.mp hk).1; omega)
  have hrpow : 0 ≤ (k : ℝ) ^ (-Δ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine (abs_add_le _ _).trans ?_
  simp only [nuCosCoeff, nuSinCoeff, hkn, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), mul_assoc]
  have hc := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (abs_nonneg (kappa (posNz k.toPNat') ω))
      (Real.abs_cos_le_one (superlacunarFreqReal k * (q : ℝ)))) hrpow
  have hs := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (abs_nonneg (kappa (negNz k.toPNat') ω))
      (Real.abs_sin_le_one (superlacunarFreqReal k * (q : ℝ)))) hrpow
  linarith

/-- For $1/2 < \Delta \le 1$ and any nonempty open interval $(a, b)$, almost surely
`realNuProcess Δ` is unbounded below on $\mathbb{Q} \cap (a, b)$. -/
theorem measure_forall_exists_rat_realNuProcess_lt_eq_one {Δ : ℝ} (hΔ1 : 1 / 2 < Δ) (hΔ2 : Δ ≤ 1)
    {a b : ℝ} (hab : a < b) :
    gaussMeasure {ω : GaussOmega | ∀ M : ℝ, ∃ q : ℚ,
      a < (q : ℝ) ∧ (q : ℝ) < b ∧ realNuProcess Δ (q : ℝ) ω < -M} = 1 :=
  measure_forall_exists_rat_lt_eq_one_of_negOmega (Y := realNuProcess Δ)
    (fun q ↦ measurable_realNuProcess Δ (q : ℝ)) (ae_realNuProcess_negOmega hΔ1)
    (measure_forall_exists_rat_realNuProcess_gt_eq_one hΔ1 hΔ2 hab)

/-- Almost-sure simultaneous unboundedness of `realNuProcess Δ` on every nonempty open interval
$(a, b) \subseteq \mathbb{R}$ for $1/2 < \Delta \le 1$. -/
theorem ae_forall_rat_interval_unbounded_realNuProcess {Δ : ℝ} (hΔ1 : 1 / 2 < Δ) (hΔ2 : Δ ≤ 1) :
    ∀ᵐ ω ∂gaussMeasure, ∀ a b : ℝ, a < b → ∀ M : ℝ,
      (∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ M < realNuProcess Δ (q : ℝ) ω) ∧
      (∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ realNuProcess Δ (q : ℝ) ω < -M) ∧
      (∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ M < |realNuProcess Δ (q : ℝ) ω|) :=
  ae_forall_rat_interval_unbounded_real_core (Y := realNuProcess Δ)
    (fun q ↦ measurable_realNuProcess Δ (q : ℝ))
    (fun hab ↦ measure_forall_exists_rat_realNuProcess_gt_eq_one hΔ1 hΔ2 hab)
    (fun hab ↦ measure_forall_exists_rat_realNuProcess_lt_eq_one hΔ1 hΔ2 hab)

/-- Almost-sure sample-path discontinuity of `realNuProcess Δ` on every nondegenerate closed
interval $[a, b]$ for $1/2 < \Delta \le 1$. -/
theorem ae_not_continuousOn_realNuProcess {Δ : ℝ} (hΔ1 : 1 / 2 < Δ) (hΔ2 : Δ ≤ 1) :
    ∀ᵐ ω ∂gaussMeasure, ∀ a b : ℝ, a < b →
      ¬ ContinuousOn (fun t : ℝ ↦ realNuProcess Δ t ω) (Set.Icc a b) :=
  ae_not_continuousOn_of_rat_norm_unbounded (realNuProcess Δ) <|
    (ae_forall_rat_interval_unbounded_realNuProcess hΔ1 hΔ2).mono fun _ hω a b hab M ↦ by
      simpa [Real.norm_eq_abs] using (hω a b hab M).2.2

/-- Almost-sure sample-path discontinuity of `realNuProcess Δ` on every nonempty open interval
$(a, b)$ for $1/2 < \Delta \le 1$. -/
theorem ae_not_continuousOn_Ioo_realNuProcess {Δ : ℝ} (hΔ1 : 1 / 2 < Δ) (hΔ2 : Δ ≤ 1) :
    ∀ᵐ ω ∂gaussMeasure, ∀ a b : ℝ, a < b →
      ¬ ContinuousOn (fun t : ℝ ↦ realNuProcess Δ t ω) (Set.Ioo a b) :=
  ae_not_continuousOn_Ioo_of_not_Icc (realNuProcess Δ) (ae_not_continuousOn_realNuProcess hΔ1 hΔ2)

/-- Almost-sure nowhere continuity of sample paths of `realNuProcess Δ` for $1/2 < \Delta \le 1$. -/
theorem ae_forall_not_continuousAt_realNuProcess {Δ : ℝ} (hΔ1 : 1 / 2 < Δ) (hΔ2 : Δ ≤ 1) :
    ∀ᵐ ω ∂gaussMeasure, ∀ t₀ : ℝ, ¬ ContinuousAt (fun t : ℝ ↦ realNuProcess Δ t ω) t₀ :=
  ae_forall_not_continuousAt_of_rat_norm_unbounded (realNuProcess Δ) <|
    (ae_forall_rat_interval_unbounded_realNuProcess hΔ1 hΔ2).mono fun _ hω a b hab M ↦ by
      simpa [Real.norm_eq_abs] using (hω a b hab M).2.2

/-- Almost surely the sample path of `realNuProcess Δ` is not globally continuous for
$1/2 < \Delta \le 1$. -/
theorem ae_not_continuous_realNuProcess {Δ : ℝ} (hΔ1 : 1 / 2 < Δ) (hΔ2 : Δ ≤ 1) :
    ∀ᵐ ω ∂gaussMeasure, ¬ Continuous (fun t : ℝ ↦ realNuProcess Δ t ω) :=
  ae_not_continuous_of_not_Icc (realNuProcess Δ) (ae_not_continuousOn_realNuProcess hΔ1 hΔ2)

end RealNuDiscontinuity

end Papers.arxiv_2110_01998
