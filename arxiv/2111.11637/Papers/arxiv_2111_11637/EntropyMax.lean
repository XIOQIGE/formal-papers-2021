module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ru-Han Chen, Longguang Li, Jian Zhang,
   Wenyi Zhang, Jing Zhou, "On the Capacity of MISO Optical Intensity Channels With Per-Antenna
   Intensity Constraints", arXiv:2111.11637, https://arxiv.org/abs/2111.11637, DOI:
   https://doi.org/10.1109/tit.2022.3150856. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_11637.Decomposition
public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.Entropy.Euclidean

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Maximum-Entropy Dual Optimization and KKT Attainment (`ecmc:lbd`, `bcmc:lbd`)

This module develops the dual entropy-maximization theory underlying the EPI capacity lower bounds
in Section V-A (`ecmc:lbd`, `bcmc:lbd`) and Appendix A (`app:lbd`) of:
Ru-Han Chen, Longguang Li, Jian Zhang, Wenyi Zhang, and Jing Zhou,
*On the Capacity of MISO Optical Intensity Channels With Per-Antenna Intensity Constraints*
(`arXiv:2111.11637v2`).

## Main declarations

* `zetaFun_eq_integral`, `zetaFun_pos`, `continuous_zetaFun`: integral formula and regularity
* `dualBasis`, `dualExponent`, `dualNormConst_zero_eq_integral`, `dualEntropyObj_eq_dualNormConst`:
  equivalence between the closed-form `zetaFun` dual objective and its integral representation
* `dualProfileObj`, `gammaE_eq_sInf_dualProfileObj`, `gammaB_eq_sInf_dualProfileObj`: exact
  elimination of `ν₀`
* `exists_isMinOn_dualProfileObj_ec`, `exists_isMinOn_dualProfileObj_bc`: coercivity and global
  dual attainment on the EC (`α₀ < 1`) and BC dual cones
* `maxEntropyPDF`, `maxEntropyMeasure`, `exists_maxEntropyMeasure_ec`,
  `exists_maxEntropyMeasure_bc`: KKT primal feasibility, complementary slackness, and strong
  duality achieving `gammaE` (`α₀ < 1`) and `gammaB`
* `tailGain`, `tailIntensity`, `gammaE_eq_tail_of_first_eq_one`: reduction of `α₀ = 1` when
  `2 ≤ n`

## Source correspondence

* Section V-A (Theorems 3 and 4, `eq:gammaE`, `eq:gammaB`, `eq:maxent`)
  and Appendix A (`app:lbd`) of `revised_version_black.tex` (`arXiv:2111.11637v2`)
-/

public section

namespace Papers.arxiv_2111_11637

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

private lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have h1 := hf a
      fun_prop
  exact h Finset.univ

/-! ### Integral Form of `zetaFun`, `dualExponent`, and `dualEntropyObj` -/

/-- Integral representation `ζ(x) = ∫_{0}^{1} exp(t x) dt`. -/
theorem zetaFun_eq_integral (x : ℝ) : zetaFun x = ∫ t in (0 : ℝ)..1, Real.exp (t * x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [zetaFun_of_ne_zero hx]
    have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ Real.exp (u * x) / x) (Real.exp (t * x)) t := fun t _ ↦ by
      simpa [id, mul_div_cancel_right₀ _ hx] using (((hasDerivAt_id t).mul_const x).exp).div_const x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (t * x)).intervalIntegrable 0 1)]
    simp [sub_div]

/-- Strict positivity `0 < ζ(x)` for every `x : ℝ`. -/
theorem zetaFun_pos (x : ℝ) : 0 < zetaFun x := by
  rw [zetaFun_eq_integral, intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_pos_iff_support_of_nonneg_ae (μ := (volume : Measure ℝ))
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (t * x)).integrableOn_Ioc).mpr ?_
  have hsupp : Function.support (fun t : ℝ ↦ Real.exp (t * x)) ∩ Set.Ioc 0 1 = Set.Ioc 0 1 := by
    ext t; simp [(Real.exp_pos _).ne']
  rw [hsupp, Real.volume_Ioc]; simp

/-- Global continuity of `zetaFun` on `ℝ`. -/
theorem continuous_zetaFun : Continuous zetaFun := by
  rw [continuous_iff_continuousAt]; intro x₀
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    have hlim : Tendsto (fun x : ℝ ↦ (Real.exp x - 1) / x) (𝓝[≠] 0) (𝓝 1) := by
      have hs := hasDerivAt_iff_tendsto_slope.mp (by simpa using Real.hasDerivAt_exp 0)
      have heq_slope : slope Real.exp 0 = fun x ↦ (Real.exp x - 1) / x := by
        ext x; simp [slope_def_field, Real.exp_zero]
      rwa [heq_slope] at hs
    have heq : zetaFun =ᶠ[𝓝[≠] (0 : ℝ)] fun x ↦ (Real.exp x - 1) / x :=
      eventually_nhdsWithin_of_forall fun _ hx ↦ zetaFun_of_ne_zero hx
    rw [← continuousWithinAt_compl_self]
    exact (hlim.congr' heq.symm).trans (by simp [zetaFun_zero])
  · have hcont : ContinuousAt (fun x : ℝ ↦ (Real.exp x - 1) / x) x₀ := by
      fun_prop (disch := exact hx₀)
    exact hcont.congr_of_eventuallyEq (by
      filter_upwards [isOpen_ne.mem_nhds hx₀] with x hx; exact zetaFun_of_ne_zero hx)

/-- Linear/hinge basis function `g_0(s) = s` and `g_i(s) = (s - H_{[i]})_+` for `i ≥ 1`. -/
def dualBasis {n : ℕ} (h : Fin n → ℝ) (i : Fin n) (s : ℝ) : ℝ :=
  if (i : ℕ) = 0 then s else max (s - partialGainSum h i) 0

lemma dualBasis_def {n : ℕ} (h : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    dualBasis h i s = if (i : ℕ) = 0 then s else max (s - partialGainSum h i) 0 := by rfl

lemma dualBasis_eq_posPart {n : ℕ} (h : Fin n → ℝ) (i : Fin n) {s : ℝ} (hs : 0 ≤ s) :
    dualBasis h i s = max (s - partialGainSum h i) 0 := by
  rw [dualBasis_def]; split_ifs with hi
  · rw [hi, partialGainSum_zero, sub_zero, max_eq_left hs]
  · rfl

lemma continuous_dualBasis {n : ℕ} (h : Fin n → ℝ) (i : Fin n) : Continuous (dualBasis h i) := by
  rw [show dualBasis h i = fun s ↦ if (i : ℕ) = 0 then s else max (s - partialGainSum h i) 0 from
    funext (dualBasis_def h i)]
  split_ifs <;> fun_prop

lemma abs_dualBasis_sub_le {n : ℕ} (h : Fin n → ℝ) (i : Fin n) (s t : ℝ) :
    |dualBasis h i s - dualBasis h i t| ≤ |s - t| := by
  rw [dualBasis_def, dualBasis_def]; split_ifs
  · exact le_rfl
  · refine (abs_max_sub_max_le_abs (s - partialGainSum h i) (t - partialGainSum h i) 0).trans ?_
    rw [show (s - partialGainSum h i) - (t - partialGainSum h i) = s - t by ring]

private lemma abs_dualBasis_le_one_add {n : ℕ} (h : Fin n → ℝ) (i : Fin n) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : |dualBasis h i s| ≤ 1 + |partialGainSum h i| := by
  rw [dualBasis_eq_posPart h i hs.1, abs_of_nonneg (le_max_right _ _)]
  refine max_le ((le_abs_self _).trans ((abs_sub s (partialGainSum h i)).trans ?_)) (by positivity)
  rw [abs_of_nonneg hs.1]; linarith [hs.2]

/-- Piecewise-linear exponent `-λ₀ s - ∑_{i ≥ 1} λ_i (s - H_{[i]})_+` in `eq:maxent`. -/
def dualExponent {n : ℕ} (h : Fin n → ℝ) (lam : Fin n → ℝ) (s : ℝ) : ℝ :=
  -((if hn : 0 < n then lam ⟨0, hn⟩ else 0) * s) -
    ∑ i : Fin n, if 1 ≤ (i : ℕ) then lam i * max (s - partialGainSum h i) 0 else 0

lemma dualExponent_def {n : ℕ} (h : Fin n → ℝ) (lam : Fin n → ℝ) (s : ℝ) :
    dualExponent h lam s = -((if hn : 0 < n then lam ⟨0, hn⟩ else 0) * s) -
      ∑ i : Fin n, if 1 ≤ (i : ℕ) then lam i * max (s - partialGainSum h i) 0 else 0 := by rfl

lemma dualExponent_eq_neg_sum {n : ℕ} (hn : 0 < n) (h lam : Fin n → ℝ) (s : ℝ) :
    dualExponent h lam s = -∑ i : Fin n, lam i * dualBasis h i s := by
  rw [dualExponent_def, dite_eq_left hn]
  have hsplit : ∑ i : Fin n, lam i * dualBasis h i s =
      lam ⟨0, hn⟩ * dualBasis h ⟨0, hn⟩ s +
        ∑ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), lam i * dualBasis h i s :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))).symm
  have h0 : dualBasis h ⟨0, hn⟩ s = s := by simp [dualBasis_def]
  have hrest : ∑ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), lam i * dualBasis h i s =
      ∑ i : Fin n, if 1 ≤ (i : ℕ) then lam i * max (s - partialGainSum h i) 0 else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext i; simp [Fin.ext_iff]; omega) fun i hi ↦ ?_
    have hi0 : (i : ℕ) ≠ 0 := by have := (Finset.mem_filter.mp hi).2; omega
    simp [dualBasis_def, hi0]
  rw [hsplit, h0, hrest]; ring

lemma continuous_dualExponent {n : ℕ} (h lam : Fin n → ℝ) : Continuous (dualExponent h lam) := by
  have hrew : dualExponent h lam = fun s ↦ -((if hn : 0 < n then lam ⟨0, hn⟩ else 0) * s) -
      ∑ i : Fin n, if 1 ≤ (i : ℕ) then lam i * max (s - partialGainSum h i) 0 else 0 :=
    funext (dualExponent_def h lam)
  rw [hrew]
  exact (continuous_const.mul continuous_id).neg.sub
    (continuous_sum_univ fun i ↦ by split_ifs <;> fun_prop)

lemma dualExponent_add {n : ℕ} (hn : 0 < n) (h lam₁ lam₂ : Fin n → ℝ) (s : ℝ) :
    dualExponent h (lam₁ + lam₂) s = dualExponent h lam₁ s + dualExponent h lam₂ s := by
  simp_rw [dualExponent_eq_neg_sum hn, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

lemma dualExponent_smul {n : ℕ} (hn : 0 < n) (c : ℝ) (h lam : Fin n → ℝ) (s : ℝ) :
    dualExponent h (c • lam) s = c * dualExponent h lam s := by
  simp_rw [dualExponent_eq_neg_sum hn, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

lemma dualExponent_lipschitz {n : ℕ} (hn : 0 < n) (h lam : Fin n → ℝ) (s t : ℝ) :
    |dualExponent h lam s - dualExponent h lam t| ≤ (∑ i : Fin n, |lam i|) * |s - t| := by
  rw [dualExponent_eq_neg_sum hn, dualExponent_eq_neg_sum hn, neg_sub_neg]
  have hsub : ∑ i : Fin n, lam i * dualBasis h i t - ∑ i : Fin n, lam i * dualBasis h i s =
      ∑ i : Fin n, lam i * (dualBasis h i t - dualBasis h i s) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsub, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (abs_dualBasis_sub_le h i s t) (abs_nonneg _)

/-- Integral form `dualNormConst h lam 0 = ∫_0^1 exp(dualExponent h lam s) ds`. -/
theorem dualNormConst_zero_eq_integral {n : ℕ} (h lam : Fin n → ℝ) :
    dualNormConst h lam 0 = ∫ s in (0 : ℝ)..1, Real.exp (dualExponent h lam s) := by
  rw [dualNormConst_def, add_zero]; rfl

/-- Strict positivity of `dualNormConst h lam 0`. -/
theorem dualNormConst_zero_pos {n : ℕ} (h lam : Fin n → ℝ) : 0 < dualNormConst h lam 0 := by
  rw [dualNormConst_zero_eq_integral, intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_pos_iff_support_of_nonneg_ae (μ := (volume : Measure ℝ))
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    (Real.continuous_exp.comp (continuous_dualExponent h lam)).integrableOn_Ioc).mpr ?_
  have hsupp : Function.support (fun s ↦ Real.exp (dualExponent h lam s)) ∩ Set.Ioc 0 1 =
      Set.Ioc 0 1 := by ext s; simp [(Real.exp_pos _).ne']
  rw [hsupp, Real.volume_Ioc]; simp

private lemma dualExponent_on_subinterval {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    (lam : Fin n → ℝ) (k : Fin n) {s : ℝ}
    (hs : s ∈ Set.Icc (partialGainSum h k.1) (partialGainSum h (k.1 + 1))) :
    dualExponent h lam s =
      (-(if hn : 0 < n then lam ⟨0, hn⟩ else 0) * partialGainSum h k +
        ∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < (k : ℕ) then
          lam i * (partialGainSum h i - partialGainSum h k) else 0) -
      (∑ i : Fin n, if (i : ℕ) ≤ (k : ℕ) then lam i else 0) * (s - partialGainSum h k) := by
  have hn : 0 < n := hh.pos_dim
  have hm := monotone_partialGainSum (fun j ↦ (hh.pos j).le)
  rw [dualExponent_def, dite_eq_left hn]
  have hsum_max : (∑ i : Fin n, if 1 ≤ (i : ℕ) then lam i * max (s - partialGainSum h i) 0 else 0) =
      ∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ (k : ℕ) then
        lam i * (s - partialGainSum h i) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : 1 ≤ (i : ℕ)
    · by_cases hik : (i : ℕ) ≤ (k : ℕ)
      · rw [max_eq_left (sub_nonneg.mpr ((hm hik).trans hs.1))]; simp [h1, hik]
      · rw [max_eq_right (sub_nonpos.mpr
          (hs.2.trans (hm (Nat.succ_le_of_lt (lt_of_not_ge hik)))))]; simp [h1, hik]
    · simp [h1]
  have hsplit : (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ (k : ℕ) then
      lam i * (s - partialGainSum h i) else 0) =
      (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < (k : ℕ) then
        lam i * (partialGainSum h k - partialGainSum h i) else 0) +
      (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ (k : ℕ) then lam i else 0) *
        (s - partialGainSum h k) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : 1 ≤ (i : ℕ)
    · by_cases hlt : (i : ℕ) < (k : ℕ)
      · have hle : (i : ℕ) ≤ (k : ℕ) := hlt.le
        simp only [h1, hlt, hle, true_and, ite_true]; ring
      · by_cases hle : (i : ℕ) ≤ (k : ℕ)
        · have hik : (i : ℕ) = (k : ℕ) := by omega
          simp only [h1, hlt, hle, true_and, ite_true, ite_false]; rw [hik]; ring
        · simp only [h1, hlt, hle, true_and, ite_false]; ring
    · simp only [h1, false_and, ite_false]; ring
  have h0 : (∑ i : Fin n, if (i : ℕ) ≤ (k : ℕ) then lam i else 0) =
      lam ⟨0, hn⟩ + ∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ (k : ℕ) then lam i else 0 := by
    have h0t : lam ⟨0, hn⟩ = ∑ i : Fin n, if (i : ℕ) = 0 then lam i else 0 := by
      rw [Finset.sum_eq_single ⟨0, hn⟩] <;> simp (config := { contextual := true }) [Fin.ext_iff]
    rw [h0t, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases h0' : (i : ℕ) = 0 <;> by_cases hle : (i : ℕ) ≤ (k : ℕ) <;> simp [h0', hle]
  have hneg : -(∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < (k : ℕ) then
      lam i * (partialGainSum h k - partialGainSum h i) else 0) =
      ∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < (k : ℕ) then
        lam i * (partialGainSum h i - partialGainSum h k) else 0 := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  rw [hsum_max, hsplit, h0]; linarith

private lemma integral_exp_sub_mul_of_pos {d : ℝ} (hd : 0 < d) (b : ℝ) :
    ∫ t in (0 : ℝ)..d, Real.exp (-(b * t)) = d * zetaFun (-b * d) := by
  have hs := intervalIntegral.integral_comp_mul_left
    (f := fun t ↦ Real.exp (t * (-b))) (a := 0) (b := 1) hd.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hs
  have hcomp : ∫ t in (0 : ℝ)..d, Real.exp (t * (-b)) =
      d * ∫ u in (0 : ℝ)..1, Real.exp (u * (-b * d)) := by
    calc ∫ t in (0 : ℝ)..d, Real.exp (t * (-b))
        = d * (d⁻¹ * ∫ t in (0 : ℝ)..d, Real.exp (t * (-b))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
      _ = d * ∫ u in (0 : ℝ)..1, Real.exp (d * u * -b) := by rw [hs]
      _ = d * ∫ u in (0 : ℝ)..1, Real.exp (u * (-b * d)) := by
          congr 1; exact intervalIntegral.integral_congr fun u _ ↦ by ring_nf
  rw [show (fun t : ℝ ↦ Real.exp (-(b * t))) = fun t ↦ Real.exp (t * (-b)) from by ext; ring_nf,
    hcomp, zetaFun_eq_integral]

/-- Equivalence between `dualEntropyObj h α ν₀ lam` and the integral expression using
`dualNormConst h lam 0`. -/
theorem dualEntropyObj_eq_dualNormConst {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    (α : Fin n → ℝ) (ν₀ : ℝ) (lam : Fin n → ℝ) :
    dualEntropyObj h α ν₀ lam =
      (∑ i : Fin n, lam i * ((1 - partialGainSum h i) * residualMean h α i)) - 1 - ν₀ +
        Real.exp ν₀ * dualNormConst h lam 0 := by
  rw [dualEntropyObj_def, dualNormConst_zero_eq_integral]
  congr 1; congr 1; symm
  have hsum_adj : ∫ s in (0 : ℝ)..1, Real.exp (dualExponent h lam s) =
      ∑ k : Fin n, ∫ s in partialGainSum h k..partialGainSum h (k.1 + 1),
        Real.exp (dualExponent h lam s) := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (μ := volume) (a := fun k : ℕ ↦ partialGainSum h k) (n := n)
      (f := fun s ↦ Real.exp (dualExponent h lam s))
      (fun _ _ ↦ (Real.continuous_exp.comp (continuous_dualExponent h lam)).intervalIntegrable _ _)
    rw [partialGainSum_zero, partialGainSum_n hh] at hadj
    rw [← hadj, Fin.sum_univ_eq_sum_range (fun m ↦
      ∫ s in partialGainSum h m..partialGainSum h (m + 1), Real.exp (dualExponent h lam s))]
  rw [hsum_adj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_step : partialGainSum h (k.1 + 1) = partialGainSum h k + h k :=
    partialGainSum_succ_of_lt h k.isLt
  let a : ℝ := -(if hn : 0 < n then lam ⟨0, hn⟩ else 0) * partialGainSum h k +
    ∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < (k : ℕ) then
      lam i * (partialGainSum h i - partialGainSum h k) else 0
  let b : ℝ := ∑ i : Fin n, if (i : ℕ) ≤ (k : ℕ) then lam i else 0
  have hcongr : ∫ s in partialGainSum h k..partialGainSum h (k.1 + 1),
      Real.exp (dualExponent h lam s) =
      ∫ s in partialGainSum h k..(partialGainSum h k + h k),
        Real.exp (a - b * (s - partialGainSum h k)) := by
    rw [hk_step]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by linarith [(hh.pos k).le])] at hs
    exact congrArg Real.exp (dualExponent_on_subinterval hh lam k (hk_step ▸ hs))
  have hshift := intervalIntegral.integral_comp_add_right
    (f := fun s ↦ Real.exp (a - b * (s - partialGainSum h k))) (partialGainSum h k)
    (a := 0) (b := h k)
  simp only [zero_add, add_sub_cancel_right] at hshift
  have hshift' : ∫ s in partialGainSum h k..(partialGainSum h k + h k),
      Real.exp (a - b * (s - partialGainSum h k)) =
      ∫ t in (0 : ℝ)..(h k), Real.exp (a - b * t) := by
    rw [add_comm (partialGainSum h k) (h k), hshift]
  have hexp_mul : (fun t : ℝ ↦ Real.exp (a - b * t)) =
      fun t ↦ Real.exp a * Real.exp (-(b * t)) := by
    ext t; rw [sub_eq_add_neg, Real.exp_add]
  rw [hcongr, hshift', hexp_mul, intervalIntegral.integral_const_mul,
    integral_exp_sub_mul_of_pos (hh.pos k) b]
  dsimp only [a, b]; ring_nf

/-! ### Reduced Dual Objective Eliminating `ν₀` -/

/-- Dual profile objective `Ψ(λ) = ∑_i λ_i C_i + log ∫_0^1 exp(dualExponent h λ s) ds`. -/
noncomputable def dualProfileObj {n : ℕ} (h α lam : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, lam i * ((1 - partialGainSum h i) * residualMean h α i)) +
    Real.log (dualNormConst h lam 0)

lemma dualProfileObj_def {n : ℕ} (h α lam : Fin n → ℝ) :
    dualProfileObj h α lam =
      (∑ i : Fin n, lam i * ((1 - partialGainSum h i) * residualMean h α i)) +
        Real.log (dualNormConst h lam 0) := by rfl

lemma continuous_dualNormConst_zero {n : ℕ} (h : Fin n → ℝ) :
    Continuous (fun lam : Fin n → ℝ ↦ dualNormConst h lam 0) := by
  rw [continuous_iff_continuousAt]; intro lam₀
  have hrew : (fun lam : Fin n → ℝ ↦ dualNormConst h lam 0) =
      fun lam ↦ ∫ s in Set.Ioc (0 : ℝ) 1, Real.exp (dualExponent h lam s) := by
    ext lam; rw [dualNormConst_zero_eq_integral, intervalIntegral.integral_of_le zero_le_one]
  rw [hrew]
  let B₀ : ℝ := ∑ i : Fin n, (|lam₀ i| + 1) * (1 + |partialGainSum h i|)
  refine continuousAt_of_dominated (bound := fun _ ↦ Real.exp B₀)
    (Eventually.of_forall fun lam ↦
      (Real.continuous_exp.comp (continuous_dualExponent h lam)).aestronglyMeasurable)
    (by
      filter_upwards [Metric.ball_mem_nhds lam₀ one_pos] with lam hlam
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [dualExponent_def, B₀]
      · rw [dualExponent_eq_neg_sum hn]
        refine (le_abs_self _).trans ?_
        rw [abs_neg]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [abs_mul]
        have hli : |lam i| ≤ |lam₀ i| + 1 := by
          have h1 : |lam i - lam₀ i| < 1 := (norm_le_pi_norm (lam - lam₀) i).trans_lt hlam
          linarith [abs_sub_abs_le_abs_sub (lam i) (lam₀ i)]
        exact mul_le_mul hli (abs_dualBasis_le_one_add h i (Set.Ioc_subset_Icc_self hs))
          (abs_nonneg _) (by positivity))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (ae_of_all _ fun s ↦ Continuous.continuousAt (by
      have hlam_cont : Continuous (fun lam : Fin n → ℝ ↦ dualExponent h lam s) := by
        simp_rw [dualExponent_def]
        refine Continuous.sub (Continuous.neg ?_)
          (continuous_sum_univ fun i ↦ by split_ifs <;> fun_prop)
        split_ifs <;> fun_prop
      exact Real.continuous_exp.comp hlam_cont))

lemma continuous_dualProfileObj {n : ℕ} (h α : Fin n → ℝ) : Continuous (dualProfileObj h α) := by
  have hrew : dualProfileObj h α = fun lam ↦
      (∑ i : Fin n, lam i * ((1 - partialGainSum h i) * residualMean h α i)) +
        Real.log (dualNormConst h lam 0) := funext (dualProfileObj_def h α)
  rw [hrew]
  exact Continuous.add
    (continuous_sum_univ fun i ↦ (continuous_apply i).mul continuous_const)
    ((continuous_dualNormConst_zero h).log fun lam ↦ (dualNormConst_zero_pos h lam).ne')

lemma dualProfileObj_le_dualEntropyObj {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    (α : Fin n → ℝ) (ν₀ : ℝ) (lam : Fin n → ℝ) :
    dualProfileObj h α lam ≤ dualEntropyObj h α ν₀ lam := by
  rw [dualEntropyObj_eq_dualNormConst hh, dualProfileObj_def]
  set Z := dualNormConst h lam 0
  have hexp : Real.exp ν₀ * Z = Real.exp (ν₀ + Real.log Z) := by
    rw [Real.exp_add, Real.exp_log (dualNormConst_zero_pos h lam)]
  linarith [Real.add_one_le_exp (ν₀ + Real.log Z)]

lemma dualEntropyObj_optimal_nu0 {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    (α lam : Fin n → ℝ) :
    dualEntropyObj h α (-Real.log (dualNormConst h lam 0)) lam = dualProfileObj h α lam := by
  rw [dualEntropyObj_eq_dualNormConst hh, dualProfileObj_def, Real.exp_neg,
    Real.exp_log (dualNormConst_zero_pos h lam),
    inv_mul_cancel₀ (dualNormConst_zero_pos h lam).ne']; ring

/-- Equal-cost dual cone `{λ : Fin n → ℝ | ∀ i > 0, 0 ≤ λ_i}`. -/
def ecDualCone (n : ℕ) : Set (Fin n → ℝ) := {lam | ∀ i : Fin n, 0 < (i : ℕ) → 0 ≤ lam i}

/-- Bounded-cost dual cone `{λ : Fin n → ℝ | ∀ i, 0 ≤ λ_i}`. -/
def bcDualCone (n : ℕ) : Set (Fin n → ℝ) := {lam | ∀ i : Fin n, 0 ≤ lam i}

lemma isClosed_ecDualCone (n : ℕ) : IsClosed (ecDualCone n) := by
  rw [show ecDualCone n = ⋂ (i : Fin n) (_ : 0 < (i : ℕ)), {lam : Fin n → ℝ | 0 ≤ lam i} by
    ext lam; simp [ecDualCone]]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (continuous_apply i)

lemma isClosed_bcDualCone (n : ℕ) : IsClosed (bcDualCone n) := by
  rw [show bcDualCone n = ⋂ (i : Fin n), {lam : Fin n → ℝ | 0 ≤ lam i} by
    ext lam; simp [bcDualCone]]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)

private lemma sInf_dualEntropyObj_eq_sInf_dualProfileObj {n : ℕ} {h : Fin n → ℝ}
    (hh : IsGainVector h) (α : Fin n → ℝ) (K : Set (Fin n → ℝ)) (h0K : (0 : Fin n → ℝ) ∈ K) :
    sInf {dualEntropyObj h α ν₀ lam | (ν₀ : ℝ) (lam : Fin n → ℝ) (_ : lam ∈ K)} =
      sInf (dualProfileObj h α '' K) := by
  let S₁ := {dualEntropyObj h α ν₀ lam | (ν₀ : ℝ) (lam : Fin n → ℝ) (_ : lam ∈ K)}
  let S₂ := dualProfileObj h α '' K
  have hsub : S₂ ⊆ S₁ := by
    rintro _ ⟨lam, hlam, rfl⟩
    exact ⟨-Real.log (dualNormConst h lam 0), lam, hlam, dualEntropyObj_optimal_nu0 hh α lam⟩
  have hlb : ∀ x ∈ S₁, ∃ y ∈ S₂, y ≤ x := by
    rintro _ ⟨ν₀, lam, hlam, rfl⟩
    exact ⟨dualProfileObj h α lam, ⟨lam, hlam, rfl⟩, dualProfileObj_le_dualEntropyObj hh α ν₀ lam⟩
  have hbdd : BddBelow S₁ ↔ BddBelow S₂ :=
    ⟨fun ⟨m, hm⟩ ↦ ⟨m, fun y hy ↦ hm (hsub hy)⟩, fun ⟨m, hm⟩ ↦ ⟨m, fun x hx ↦ by
      obtain ⟨y, hy, hyx⟩ := hlb x hx; exact (hm hy).trans hyx⟩⟩
  by_cases hb : BddBelow S₂
  · refine le_antisymm
      (csInf_le_csInf (hbdd.mpr hb) ⟨dualProfileObj h α 0, ⟨0, h0K, rfl⟩⟩ hsub) ?_
    refine le_csInf ⟨dualEntropyObj h α 0 0, ⟨0, 0, h0K, rfl⟩⟩ fun x hx ↦ ?_
    obtain ⟨y, hy, hyx⟩ := hlb x hx; exact (csInf_le hb hy).trans hyx
  · rw [Real.sInf_of_not_bddBelow (mt hbdd.mp hb), Real.sInf_of_not_bddBelow hb]

/-- Elimination of `ν₀` in `gammaE`: `γ_E = inf_{λ ∈ ecDualCone n} Ψ(λ)`. -/
theorem gammaE_eq_sInf_dualProfileObj {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    (α : Fin n → ℝ) : gammaE h α = sInf (dualProfileObj h α '' ecDualCone n) := by
  rw [gammaE_def]
  exact sInf_dualEntropyObj_eq_sInf_dualProfileObj hh α (ecDualCone n) (fun _ _ ↦ le_rfl)

/-- Elimination of `ν₀` in `gammaB`: `γ_B = inf_{λ ∈ bcDualCone n} Ψ(λ)`. -/
theorem gammaB_eq_sInf_dualProfileObj {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    (α : Fin n → ℝ) : gammaB h α = sInf (dualProfileObj h α '' bcDualCone n) := by
  rw [gammaB_def]
  exact sInf_dualEntropyObj_eq_sInf_dualProfileObj hh α (bcDualCone n) (fun _ ↦ le_rfl)

/-! ### Coercivity and Global Attainment on the Dual Cones -/

private lemma real_sub_log_one_add_ge {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    (c / 2) * x - (c / 2 - Real.log (c / 2) - 1) ≤ c * x - Real.log (x + 1) := by
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (c / 2) * (x + 1) by positivity)
  rw [Real.log_mul (by positivity) (by positivity)] at hlog; linarith

private lemma log_dualNormConst_zero_ge {n : ℕ} (hn : 0 < n) (h lam : Fin n → ℝ)
    {sstar : ℝ} (hsstar : sstar ∈ Set.Icc (0 : ℝ) 1) :
    dualExponent h lam sstar - 1 / 2 - Real.log 2 - Real.log ((∑ i : Fin n, |lam i|) + 1) ≤
      Real.log (dualNormConst h lam 0) := by
  let L₁ : ℝ := ∑ i : Fin n, |lam i|
  have hL₁_nn : 0 ≤ L₁ := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  let r : ℝ := 1 / (2 * (L₁ + 1))
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 / 2 := by
    dsimp only [r]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsub_int : ∃ a : ℝ, 0 ≤ a ∧ a + r ≤ 1 ∧ ∀ s ∈ Set.Icc a (a + r), |s - sstar| ≤ r := by
    rcases le_or_gt sstar (1 / 2) with hs | hs
    · refine ⟨sstar, hsstar.1, by linarith, fun s hs' ↦ ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hs'.1)]; linarith [hs'.2]
    · refine ⟨sstar - r, by linarith, by linarith [hsstar.2], fun s hs' ↦ ?_⟩
      rw [sub_add_cancel] at hs'
      rw [abs_of_nonpos (sub_nonpos.mpr hs'.2)]; linarith [hs'.1]
  rcases hsub_int with ⟨a, ha0, har, ha_dist⟩
  have hZ_sub : r * Real.exp (dualExponent h lam sstar - 1 / 2) ≤ dualNormConst h lam 0 := by
    rw [dualNormConst_zero_eq_integral, intervalIntegral.integral_of_le zero_le_one]
    have hsub_ioc : Set.Ioc a (a + r) ⊆ Set.Ioc 0 1 := fun s hs ↦
      ⟨lt_of_le_of_lt ha0 hs.1, hs.2.trans har⟩
    have hsub_ae : Set.Ioc a (a + r) ≤ᵐ[volume] Set.Ioc 0 1 :=
      ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub_ioc, measure_empty])
    have hmono := setIntegral_mono_set
      (Real.continuous_exp.comp (continuous_dualExponent h lam)).integrableOn_Ioc
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hsub_ae
    have hlow : r * Real.exp (dualExponent h lam sstar - 1 / 2) ≤
        ∫ s in Set.Ioc a (a + r), Real.exp (dualExponent h lam s) := by
      have hconst : r * Real.exp (dualExponent h lam sstar - 1 / 2) =
          ∫ _ in Set.Ioc a (a + r), Real.exp (dualExponent h lam sstar - 1 / 2) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]; ring_nf
      rw [hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (Real.continuous_exp.comp (continuous_dualExponent h lam)).integrableOn_Ioc
        measurableSet_Ioc fun s hs ↦ Real.exp_le_exp.mpr ?_
      have hlip := dualExponent_lipschitz hn h lam s sstar
      have hLr : L₁ * r ≤ 1 / 2 := by
        dsimp only [r]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith [(abs_le.mp hlip).1,
        mul_le_mul_of_nonneg_left (ha_dist s (Set.Ioc_subset_Icc_self hs)) hL₁_nn]
    exact hlow.trans hmono
  have hle := Real.log_le_log (by positivity) hZ_sub
  rw [Real.log_mul hr_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hle
  have hlogr : Real.log r = -Real.log 2 - Real.log (L₁ + 1) := by
    dsimp only [r]; rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (by linarith)]; ring
  linarith

private lemma sum_lam_constraint_eq_maxConvex {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) (lam : Fin n → ℝ) :
    (∑ i : Fin n, lam i * ((1 - partialGainSum h i) * residualMean h α i)) =
      ∑ k : Fin (n + 1), maxConvexMass α k * (-dualExponent h lam (partialGainSum h k)) := by
  have h1 : ∀ k : Fin (n + 1), -dualExponent h lam (partialGainSum h k) =
      ∑ i : Fin n, lam i * max (partialGainSum h k - partialGainSum h i) 0 := fun k ↦ by
    rw [dualExponent_eq_neg_sum hh.pos_dim, neg_neg]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [dualBasis_eq_posPart h i (partialGainSum_nonneg (fun j ↦ (hh.pos j).le) k)]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpull : (∑ k : Fin (n + 1), maxConvexMass α k * (lam i *
      max (partialGainSum h k - partialGainSum h i) 0)) =
      lam i * ∑ k : Fin (n + 1), maxConvexMass α k *
        max (partialGainSum h k - partialGainSum h i) 0 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hpull, ← maxConvexSLT_eq_sum h hα (partialGainSum h i),
    maxConvexSLT_partialGainSum_eq_residualMean hh hα i]

private lemma dualProfileObj_coercive_bc {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsStrictOrderedIntensity α) :
    ∃ c > 0, ∃ C : ℝ, ∀ lam ∈ bcDualCone n,
      c * (∑ i : Fin n, |lam i|) - C ≤ dualProfileObj h α lam := by
  have hn : 0 < n := hh.pos_dim
  let g : Fin n → ℝ := fun i ↦ (1 - partialGainSum h i) * residualMean h α i
  have hg_pos : ∀ i : Fin n, 0 < g i := fun i ↦ by
    dsimp only [g]; rw [residualMean_mul hh α i]
    calc 0 < h i * α i := mul_pos (hh.pos i) (hα.pos i)
      _ ≤ ∑ m : Fin n, if (i : ℕ) ≤ (m : ℕ) then h m * α m else 0 := by
        simpa using Finset.single_le_sum
          (f := fun m : Fin n ↦ if (i : ℕ) ≤ (m : ℕ) then h m * α m else 0)
          (fun m _ ↦ by split_ifs <;> [exact mul_nonneg (hh.pos m).le (hα.pos m).le; exact le_rfl])
          (Finset.mem_univ i)
  let c₀ : ℝ := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ g
  have hc₀_pos : 0 < c₀ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hg_pos i
  refine ⟨c₀ / 2, half_pos hc₀_pos, c₀ / 2 - Real.log (c₀ / 2) - 1 + (1 / 2 + Real.log 2),
    fun lam hlam ↦ ?_⟩
  let L₁ : ℝ := ∑ i : Fin n, |lam i|
  have hlin : c₀ * L₁ ≤ ∑ i : Fin n, lam i * g i := by
    rw [show L₁ = ∑ i : Fin n, lam i from Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hlam i),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [mul_comm c₀ (lam i)]
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le g (Finset.mem_univ i)) (hlam i)
  have hlog := log_dualNormConst_zero_ge hn h lam ⟨le_rfl, zero_le_one⟩
  have h0 : dualExponent h lam 0 = 0 := by
    rw [dualExponent_eq_neg_sum hn, neg_eq_zero]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [dualBasis_eq_posPart h i le_rfl, zero_sub,
        max_eq_right (neg_nonpos.mpr (partialGainSum_nonneg (fun j ↦ (hh.pos j).le) i)),
        mul_zero]
  have hpoly := real_sub_log_one_add_ge hc₀_pos
    (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ abs_nonneg (lam i))
  dsimp only [g, L₁] at hlin
  rw [h0] at hlog; rw [dualProfileObj_def]; linarith

private lemma dualProfileObj_coercive_ec {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsStrictOrderedIntensity α) (hα0 : α ⟨0, hh.pos_dim⟩ < 1) :
    ∃ c > 0, ∃ C : ℝ, ∀ lam ∈ ecDualCone n,
      c * (∑ i : Fin n, |lam i|) - C ≤ dualProfileObj h α lam := by
  have hn : 0 < n := hh.pos_dim
  have hm_pos : ∀ k : Fin (n + 1), 0 < maxConvexMass α k := fun k ↦ by
    rw [maxConvexMass_def]; split_ifs with hk0 hkn hkn
    · have hk_eq : (⟨(k : ℕ), hkn⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext hk0
      rw [hk_eq]; linarith
    · norm_num
    · exact sub_pos.mpr (hα.strictAnti (show (⟨(k : ℕ) - 1, by omega⟩ : Fin n) < ⟨k, hkn⟩ by
        change (k : ℕ) - 1 < (k : ℕ); omega))
    · rw [sub_zero]; exact hα.pos _
  let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty (maxConvexMass α)
  let hmin : ℝ := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ h
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hm_pos k
  have hhmin_pos : 0 < hmin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hh.pos i
  let c : ℝ := δ₀ * hmin / (2 * n)
  have hc_pos : 0 < c := by positivity
  refine ⟨c / 2, half_pos hc_pos, c / 2 - Real.log (c / 2) - 1 + (1 / 2 + Real.log 2),
    fun lam _ ↦ ?_⟩
  let L₁ : ℝ := ∑ i : Fin n, |lam i|
  let v : Fin (n + 1) → ℝ := fun k ↦ -dualExponent h lam (partialGainSum h k)
  obtain ⟨kstar, _, hkstar⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  let vmin : ℝ := v kstar
  have hv_ge : ∀ k, 0 ≤ v k - vmin := fun k ↦ sub_nonneg.mpr (hkstar k (Finset.mem_univ k))
  let S : ℕ → ℝ := fun j ↦ ∑ i : Fin n, if (i : ℕ) < j then lam i else 0
  have hS_step : ∀ i : Fin n, lam i = S (i.1 + 1) - S i.1 := fun i ↦ by
    dsimp only [S]; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp
    · intro m _ hm
      have hne : (m : ℕ) ≠ (i : ℕ) := fun hv ↦ hm (Fin.ext hv)
      by_cases h1 : (m : ℕ) < i.1 + 1 <;> by_cases h2 : (m : ℕ) < i.1 <;> simp [h1, h2] <;> omega
    · simp
  have hv_diff : ∀ j : Fin n, v j.succ - v j.castSucc = h j * S (j.1 + 1) := fun j ↦ by
    dsimp only [v, S]
    have h0 : ∀ k : Fin (n + 1), -dualExponent h lam (partialGainSum h k) =
        ∑ i : Fin n, lam i * max (partialGainSum h k - partialGainSum h i) 0 := fun k ↦ by
      rw [dualExponent_eq_neg_sum hn, neg_neg]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [dualBasis_eq_posPart h i (partialGainSum_nonneg (fun m ↦ (hh.pos m).le) k)]
    rw [h0 j.succ, h0 j.castSucc, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm := monotone_partialGainSum (fun m ↦ (hh.pos m).le)
    simp only [Fin.val_succ, Fin.val_castSucc]
    by_cases hij : (i : ℕ) < j.1 + 1
    · have hi1 : (i : ℕ) ≤ j.1 + 1 := hij.le
      have hi0 : (i : ℕ) ≤ j.1 := Nat.lt_succ_iff.mp hij
      rw [max_eq_left (sub_nonneg.mpr (hm hi1)), max_eq_left (sub_nonneg.mpr (hm hi0))]
      simp only [hij, ↓reduceIte, ← mul_sub]
      rw [mul_comm (h j), partialGainSum_succ_of_lt h j.isLt]; ring
    · rw [max_eq_right (sub_nonpos.mpr (hm (by omega))),
        max_eq_right (sub_nonpos.mpr (hm (by omega)))]
      simp [hij]
  have hS_bound : ∀ j : Fin n, hmin * |S (j.1 + 1)| ≤ ∑ k : Fin (n + 1), (v k - vmin) := fun j ↦ by
    calc hmin * |S (j.1 + 1)| ≤ h j * |S (j.1 + 1)| :=
          mul_le_mul_of_nonneg_right (Finset.inf'_le h (Finset.mem_univ j)) (abs_nonneg _)
      _ = |(v j.succ - vmin) - (v j.castSucc - vmin)| := by
          rw [← abs_of_pos (hh.pos j), ← abs_mul, ← hv_diff j]; ring_nf
      _ ≤ (v j.succ - vmin) + (v j.castSucc - vmin) :=
          (abs_sub _ _).trans (by rw [abs_of_nonneg (hv_ge _), abs_of_nonneg (hv_ge _)])
      _ ≤ ∑ k : Fin (n + 1), (v k - vmin) := by
          have hne : j.succ ≠ j.castSucc := Fin.ne_of_gt (Nat.lt_succ_self _)
          calc (v j.succ - vmin) + (v j.castSucc - vmin)
              = ∑ k ∈ ({j.succ, j.castSucc} : Finset (Fin (n + 1))), (v k - vmin) := by
                rw [Finset.sum_pair hne]
            _ ≤ ∑ k : Fin (n + 1), (v k - vmin) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ hv_ge k
  have hL₁_le_S : L₁ ≤ 2 * ∑ j : Fin n, |S (j.1 + 1)| := by
    have htri : L₁ ≤ ∑ i : Fin n, (|S (i.1 + 1)| + |S i.1|) :=
      Finset.sum_le_sum fun i _ ↦ (congrArg abs (hS_step i)).trans_le (abs_sub _ _)
    have hshift : ∑ i : Fin n, |S i.1| ≤ ∑ j : Fin n, |S (j.1 + 1)| := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ |S k|),
        Fin.sum_univ_eq_sum_range (fun k ↦ |S (k + 1)|)]
      calc ∑ k ∈ Finset.range n, |S k|
          ≤ ∑ k ∈ Finset.range (n + 1), |S k| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
              fun _ _ _ ↦ abs_nonneg _
        _ = (∑ k ∈ Finset.range n, |S (k + 1)|) + |S 0| := Finset.sum_range_succ' _ n
        _ = ∑ k ∈ Finset.range n, |S (k + 1)| := by simp [S]
    rw [Finset.sum_add_distrib] at htri; linarith
  have hlin_gap : c * L₁ ≤
      (∑ i : Fin n, lam i * ((1 - partialGainSum h i) * residualMean h α i)) - vmin := by
    rw [sum_lam_constraint_eq_maxConvex hh hα.isOrderedIntensity lam]
    have hsum1 : ∑ k : Fin (n + 1), maxConvexMass α k * v k - vmin =
        ∑ k : Fin (n + 1), maxConvexMass α k * (v k - vmin) := by
      have h1 : vmin = ∑ k : Fin (n + 1), maxConvexMass α k * vmin := by
        rw [← Finset.sum_mul, sum_maxConvexMass_eq_one, one_mul]
      conv_lhs => rw [h1, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum_S : hmin * (L₁ / 2) ≤ (n : ℝ) * ∑ k : Fin (n + 1), (v k - vmin) := by
      calc hmin * (L₁ / 2) ≤ hmin * ∑ j : Fin n, |S (j.1 + 1)| :=
            mul_le_mul_of_nonneg_left (by linarith) hhmin_pos.le
        _ = ∑ j : Fin n, hmin * |S (j.1 + 1)| := Finset.mul_sum _ _ _
        _ ≤ ∑ _ : Fin n, ∑ k : Fin (n + 1), (v k - vmin) := Finset.sum_le_sum fun j _ ↦ hS_bound j
        _ = (n : ℝ) * ∑ k : Fin (n + 1), (v k - vmin) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hδ : δ₀ * ∑ k : Fin (n + 1), (v k - vmin) ≤
        ∑ k : Fin (n + 1), maxConvexMass α k * (v k - vmin) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le (maxConvexMass α) (Finset.mem_univ k)) (hv_ge k)
    rw [hsum1]
    calc c * L₁ = δ₀ * ((hmin * (L₁ / 2)) / n) := by dsimp only [c]; ring
      _ ≤ δ₀ * ∑ k : Fin (n + 1), (v k - vmin) :=
          mul_le_mul_of_nonneg_left
            ((div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (by linarith)) hδ₀_pos.le
      _ ≤ ∑ k : Fin (n + 1), maxConvexMass α k * (v k - vmin) := hδ
  have hlog := log_dualNormConst_zero_ge hn h lam (partialGainSum_mem_Icc hh kstar)
  have hpoly := real_sub_log_one_add_ge hc_pos
    (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ abs_nonneg (lam i))
  rw [show dualExponent h lam (partialGainSum h kstar) = -vmin from by dsimp only [vmin, v]; ring]
    at hlog
  dsimp only [L₁] at hlin_gap
  rw [dualProfileObj_def]; linarith

private lemma exists_isMinOn_of_coercive {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsClosed K)
    (h0K : (0 : Fin n → ℝ) ∈ K) {f : (Fin n → ℝ) → ℝ} (hf : Continuous f)
    {c C : ℝ} (hc : 0 < c) (hcoerc : ∀ lam ∈ K, c * (∑ i : Fin n, |lam i|) - C ≤ f lam) :
    ∃ lamStar ∈ K, ∀ lam ∈ K, f lamStar ≤ f lam := by
  let R : ℝ := max 1 ((f 0 + C + 1) / c)
  let B : Set (Fin n → ℝ) := K ∩ Set.pi Set.univ (fun _ ↦ Set.Icc (-R) R)
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h0B : (0 : Fin n → ℝ) ∈ B :=
    ⟨h0K, fun _ _ ↦ ⟨by simp; linarith, by simp; linarith⟩⟩
  obtain ⟨lamStar, hlamStar_B, hmin⟩ := ((isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_left
    hK).exists_isMinOn ⟨0, h0B⟩ hf.continuousOn
  refine ⟨lamStar, hlamStar_B.1, fun lam hlam ↦ ?_⟩
  by_cases hbox : ∀ i : Fin n, |lam i| ≤ R
  · exact hmin ⟨hlam, fun i _ ↦ abs_le.mp (hbox i)⟩
  · push Not at hbox; obtain ⟨i₀, hi₀⟩ := hbox
    have hsum : R < ∑ i : Fin n, |lam i| :=
      hi₀.trans_le (Finset.single_le_sum (f := fun i : Fin n ↦ |lam i|)
        (fun i _ ↦ abs_nonneg _) (Finset.mem_univ i₀))
    have hcR : f 0 + 1 ≤ c * R - C := by
      linarith [(div_le_iff₀ hc).mp (le_max_right 1 ((f 0 + C + 1) / c))]
    have hfl : f 0 + 1 < f lam :=
      (hcR.trans_lt (by nlinarith [hcoerc lam hlam])).trans_le (hcoerc lam hlam)
    exact (hmin h0B).trans (by linarith)

/-- Global dual attainment for the EC problem (`α₀ < 1`). -/
theorem exists_isMinOn_dualProfileObj_ec {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsStrictOrderedIntensity α) (hα0 : α ⟨0, hh.pos_dim⟩ < 1) :
    ∃ lamStar ∈ ecDualCone n,
      (∀ lam ∈ ecDualCone n, dualProfileObj h α lamStar ≤ dualProfileObj h α lam) ∧
      dualProfileObj h α lamStar = gammaE h α := by
  obtain ⟨c, hc, C, hcoerc⟩ := dualProfileObj_coercive_ec hh hα hα0
  obtain ⟨lamStar, hlamStar, hmin⟩ := exists_isMinOn_of_coercive (isClosed_ecDualCone n)
    (fun _ _ ↦ le_rfl) (continuous_dualProfileObj h α) hc hcoerc
  refine ⟨lamStar, hlamStar, hmin, ?_⟩
  rw [gammaE_eq_sInf_dualProfileObj hh α]
  refine le_antisymm (le_csInf ⟨_, ⟨lamStar, hlamStar, rfl⟩⟩
    (by rintro _ ⟨lam, hlam, rfl⟩; exact hmin lam hlam))
    (csInf_le ⟨dualProfileObj h α lamStar, by rintro _ ⟨lam, hlam, rfl⟩; exact hmin lam hlam⟩
      ⟨lamStar, hlamStar, rfl⟩)

/-- Global dual attainment for the BC problem. -/
theorem exists_isMinOn_dualProfileObj_bc {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsStrictOrderedIntensity α) :
    ∃ lamStar ∈ bcDualCone n,
      (∀ lam ∈ bcDualCone n, dualProfileObj h α lamStar ≤ dualProfileObj h α lam) ∧
      dualProfileObj h α lamStar = gammaB h α := by
  obtain ⟨c, hc, C, hcoerc⟩ := dualProfileObj_coercive_bc hh hα
  obtain ⟨lamStar, hlamStar, hmin⟩ := exists_isMinOn_of_coercive (isClosed_bcDualCone n)
    (fun _ ↦ le_rfl) (continuous_dualProfileObj h α) hc hcoerc
  refine ⟨lamStar, hlamStar, hmin, ?_⟩
  rw [gammaB_eq_sInf_dualProfileObj hh α]
  refine le_antisymm (le_csInf ⟨_, ⟨lamStar, hlamStar, rfl⟩⟩
    (by rintro _ ⟨lam, hlam, rfl⟩; exact hmin lam hlam))
    (csInf_le ⟨dualProfileObj h α lamStar, by rintro _ ⟨lam, hlam, rfl⟩; exact hmin lam hlam⟩
      ⟨lamStar, hlamStar, rfl⟩)

/-! ### KKT First-Order Conditions and Maximum-Entropy Distribution -/

/-- Candidate maximum-entropy density on `[0, 1]` induced by dual multipliers `lam`
(`eq:maxent`). -/
noncomputable def maxEntropyPDF {n : ℕ} (h lam : Fin n → ℝ) (s : ℝ) : ℝ :=
  if s ∈ Set.Icc (0 : ℝ) 1 then
    Real.exp (dualExponent h lam s) / dualNormConst h lam 0
  else 0

lemma maxEntropyPDF_def {n : ℕ} (h lam : Fin n → ℝ) (s : ℝ) :
    maxEntropyPDF h lam s = if s ∈ Set.Icc (0 : ℝ) 1 then
      Real.exp (dualExponent h lam s) / dualNormConst h lam 0 else 0 := by rfl

/-- Probability measure `maxEntropyMeasure h lam` associated with `maxEntropyPDF h lam`. -/
noncomputable def maxEntropyMeasure {n : ℕ} (h lam : Fin n → ℝ) : Measure ℝ :=
  volume.withDensity fun s ↦ ENNReal.ofReal (maxEntropyPDF h lam s)

lemma maxEntropyMeasure_def {n : ℕ} (h lam : Fin n → ℝ) :
    maxEntropyMeasure h lam = volume.withDensity fun s ↦ ENNReal.ofReal (maxEntropyPDF h lam s) :=
  by rfl

lemma maxEntropyPDF_nonneg {n : ℕ} (h lam : Fin n → ℝ) (s : ℝ) : 0 ≤ maxEntropyPDF h lam s := by
  rw [maxEntropyPDF_def]; split_ifs
  · exact div_nonneg (Real.exp_pos _).le (dualNormConst_zero_pos h lam).le
  · exact le_rfl

lemma maxEntropyPDF_bounded {n : ℕ} (h lam : Fin n → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, maxEntropyPDF h lam s ≤ M := by
  have hcont : Continuous (fun s ↦ Real.exp (dualExponent h lam s)) :=
    Real.continuous_exp.comp (continuous_dualExponent h lam)
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : (Set.Icc (0 : ℝ) 1).Nonempty) hcont.continuousOn
  refine ⟨Real.exp (dualExponent h lam s₀) / dualNormConst h lam 0,
    div_nonneg (Real.exp_pos _).le (dualNormConst_zero_pos h lam).le, fun s ↦ ?_⟩
  rw [maxEntropyPDF_def]; split_ifs with hs
  · exact div_le_div_of_nonneg_right (hs₀ hs) (dualNormConst_zero_pos h lam).le
  · exact div_nonneg (Real.exp_pos _).le (dualNormConst_zero_pos h lam).le

lemma measurable_maxEntropyPDF {n : ℕ} (h lam : Fin n → ℝ) : Measurable (maxEntropyPDF h lam) := by
  have hrew : maxEntropyPDF h lam = (Set.Icc (0 : ℝ) 1).indicator
      fun s ↦ Real.exp (dualExponent h lam s) / dualNormConst h lam 0 := by
    ext s; simp [maxEntropyPDF_def, Set.indicator_apply]
  rw [hrew]
  have hc : Continuous fun s ↦ Real.exp (dualExponent h lam s) / dualNormConst h lam 0 :=
    (Real.continuous_exp.comp (continuous_dualExponent h lam)).div_const _
  exact hc.measurable.indicator measurableSet_Icc

theorem isProbabilityDensity_maxEntropyPDF {n : ℕ} (h lam : Fin n → ℝ) :
    IsProbabilityDensity (maxEntropyPDF h lam) := by
  have hcont : Continuous (fun s ↦ Real.exp (dualExponent h lam s) / dualNormConst h lam 0) :=
    (Real.continuous_exp.comp (continuous_dualExponent h lam)).div_const _
  have hrew : maxEntropyPDF h lam = (Set.Icc (0 : ℝ) 1).indicator
      fun s ↦ Real.exp (dualExponent h lam s) / dualNormConst h lam 0 := by
    ext s; simp [maxEntropyPDF_def, Set.indicator_apply]
  refine ⟨maxEntropyPDF_nonneg h lam, ?_, ?_⟩
  · rw [hrew]
    exact (integrable_indicator_iff measurableSet_Icc).mpr hcont.continuousOn.integrableOn_Icc
  · rw [hrew, integral_indicator measurableSet_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_div,
      ← dualNormConst_zero_eq_integral, div_self (dualNormConst_zero_pos h lam).ne']

theorem isUnitSupportLaw_maxEntropyMeasure {n : ℕ} (h lam : Fin n → ℝ) :
    IsUnitSupportLaw (maxEntropyMeasure h lam) := by
  have hprob : IsProbabilityMeasure (maxEntropyMeasure h lam) :=
    (isProbabilityDensity_maxEntropyPDF h lam).isProbabilityMeasure_withDensity
  rw [isUnitSupportLaw_iff]
  refine ⟨hprob, ?_⟩
  rw [maxEntropyMeasure_def, ae_withDensity_iff (measurable_maxEntropyPDF h lam).ennreal_ofReal]
  refine ae_of_all _ fun s hs ↦ ?_
  by_contra hnot
  have h0 : maxEntropyPDF h lam s = 0 := by simp [maxEntropyPDF_def, hnot]
  exact hs (by simp [h0])

theorem integrable_mul_log_maxEntropyPDF {n : ℕ} (h lam : Fin n → ℝ) :
    Integrable (fun s ↦ maxEntropyPDF h lam s * Real.log (maxEntropyPDF h lam s)) volume := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (dualExponent h lam s) / dualNormConst h lam 0
  have hcont : Continuous fun s ↦ f s * Real.log (f s) :=
    Real.continuous_mul_log.comp
      ((Real.continuous_exp.comp (continuous_dualExponent h lam)).div_const _)
  have hrew : (fun s ↦ maxEntropyPDF h lam s * Real.log (maxEntropyPDF h lam s)) =
      (Set.Icc (0 : ℝ) 1).indicator (fun s ↦ f s * Real.log (f s)) := by
    ext s; rw [maxEntropyPDF_def, Set.indicator_apply]; split_ifs <;> simp [f]
  rw [hrew]
  exact (integrable_indicator_iff measurableSet_Icc).mpr hcont.continuousOn.integrableOn_Icc

private lemma integrableOn_finset_sum {ι : Type*} (t : Finset ι)
    {f : ι → ℝ → ℝ} {s : Set ℝ} {μ : Measure ℝ} (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ t, f i x) s μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_dualBasis_mul_maxEntropyPDF {n : ℕ} (h lam : Fin n → ℝ) (i : Fin n) :
    IntegrableOn (fun s ↦ dualBasis h i s * maxEntropyPDF h lam s) (Set.Ioc 0 1) volume := by
  obtain ⟨M, hM_nn, hM⟩ := maxEntropyPDF_bounded h lam
  refine (integrableOn_const (C := (1 + |partialGainSum h i|) * M)
    (hs := measure_Ioc_lt_top.ne)).mono'
    ((continuous_dualBasis h i).measurable.mul
      (measurable_maxEntropyPDF h lam)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (maxEntropyPDF_nonneg h lam s)]
  exact mul_le_mul (abs_dualBasis_le_one_add h i (Set.Ioc_subset_Icc_self hs)) (hM s)
    (maxEntropyPDF_nonneg h lam s) (by positivity)

private lemma shannonDiffEntropy_maxEntropyPDF {n : ℕ} (hn : 0 < n) (h lam : Fin n → ℝ) :
    shannonDiffEntropy (maxEntropyPDF h lam) =
      Real.log (dualNormConst h lam 0) +
        ∑ i : Fin n, lam i * ∫ s in (0 : ℝ)..1, dualBasis h i s * maxEntropyPDF h lam s := by
  let Z := dualNormConst h lam 0
  have hZ : 0 < Z := dualNormConst_zero_pos h lam
  have hrew : (fun s ↦ -(maxEntropyPDF h lam s * Real.log (maxEntropyPDF h lam s))) =
      (Set.Icc (0 : ℝ) 1).indicator (fun s ↦
        Real.log Z * maxEntropyPDF h lam s +
          ∑ i : Fin n, lam i * (dualBasis h i s * maxEntropyPDF h lam s)) := by
    ext s; rw [Set.indicator_apply]; split_ifs with hs
    · have hp : maxEntropyPDF h lam s = Real.exp (dualExponent h lam s) / Z := by
        simp [maxEntropyPDF_def, hs, Z]
      have hlogp : Real.log (maxEntropyPDF h lam s) =
          -(Real.log Z + ∑ i : Fin n, lam i * dualBasis h i s) := by
        rw [hp, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp, dualExponent_eq_neg_sum hn]
        ring
      rw [hlogp]
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      ring
    · simp [show maxEntropyPDF h lam s = 0 by simp [maxEntropyPDF_def, hs]]
  have h1 : ∫ s in Set.Ioc (0 : ℝ) 1, Real.log Z * maxEntropyPDF h lam s = Real.log Z := by
    rw [integral_const_mul, Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← integral_indicator measurableSet_Icc]
    have hind : (Set.Icc (0 : ℝ) 1).indicator (maxEntropyPDF h lam) = maxEntropyPDF h lam := by
      ext s; rw [Set.indicator_apply]; split_ifs with hs <;> simp [maxEntropyPDF_def, hs]
    rw [hind, (isProbabilityDensity_maxEntropyPDF h lam).integral_eq_one, mul_one]
  rw [shannonDiffEntropy_def, ← integral_neg, hrew, integral_indicator measurableSet_Icc,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, integral_add]
  · rw [h1, integral_finsetSum Finset.univ
      fun i _ ↦ (integrableOn_dualBasis_mul_maxEntropyPDF h lam i).const_mul _]
    simp_rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]; rfl
  · exact (isProbabilityDensity_maxEntropyPDF h lam).integrable.integrableOn.const_mul _
  · exact integrableOn_finset_sum Finset.univ fun i _ ↦
      (integrableOn_dualBasis_mul_maxEntropyPDF h lam i).const_mul _

theorem toReal_diffEntropy_maxEntropyMeasure {n : ℕ} (h lam : Fin n → ℝ) :
    (diffEntropy (maxEntropyMeasure h lam)).toReal = shannonDiffEntropy (maxEntropyPDF h lam) := by
  rw [maxEntropyMeasure_def, shannonDiffEntropy_eq_toReal_diffEntropy_real
    (isProbabilityDensity_maxEntropyPDF h lam) (integrable_mul_log_maxEntropyPDF h lam)]

private lemma integral_maxEntropyMeasure_eq {n : ℕ} (h lam : Fin n → ℝ) (g : ℝ → ℝ) :
    ∫ s, g s ∂(maxEntropyMeasure h lam) = ∫ s in (0 : ℝ)..1, g s * maxEntropyPDF h lam s := by
  rw [maxEntropyMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_maxEntropyPDF h lam).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun s ↦ (ENNReal.ofReal (maxEntropyPDF h lam s)).toReal • g s) =
      (Set.Icc (0 : ℝ) 1).indicator fun s ↦ g s * maxEntropyPDF h lam s := by
    ext s
    rw [Set.indicator_apply, smul_eq_mul, ENNReal.toReal_ofReal (maxEntropyPDF_nonneg h lam s)]
    split_ifs with hs
    · ring
    · simp [maxEntropyPDF_def, hs]
  rw [heq, integral_indicator measurableSet_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le zero_le_one]

private lemma hasDerivAt_dualNormConst_zero {n : ℕ} (hn : 0 < n) (h lam d : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ dualNormConst h (lam + t • d) 0)
      (∫ s in (0 : ℝ)..1, (-∑ i : Fin n, d i * dualBasis h i s) *
        Real.exp (dualExponent h lam s)) 0 := by
  let F : ℝ → ℝ → ℝ := fun t s ↦ Real.exp (dualExponent h (lam + t • d) s)
  let F' : ℝ → ℝ → ℝ := fun t s ↦
    (-∑ i : Fin n, d i * dualBasis h i s) * Real.exp (dualExponent h (lam + t • d) s)
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hF_rew : ∀ t, dualNormConst h (lam + t • d) 0 = ∫ s, F t s ∂μ := fun t ↦ by
    rw [dualNormConst_zero_eq_integral, intervalIntegral.integral_of_le zero_le_one]
  simp_rw [hF_rew]; rw [intervalIntegral.integral_of_le zero_le_one]
  let C_d : ℝ := ∑ i : Fin n, |d i| * (1 + |partialGainSum h i|)
  let B_lam : ℝ := ∑ i : Fin n, |lam i| * (1 + |partialGainSum h i|)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    (bound := fun _ ↦ C_d * Real.exp (B_lam + C_d)) (x₀ := (0 : ℝ)) (s := Set.Ioo (-1 : ℝ) 1)
    (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun _ ↦
      (Real.continuous_exp.comp (continuous_dualExponent h _)).aestronglyMeasurable)
    (by
      rw [show F 0 = fun s ↦ Real.exp (dualExponent h lam s) from by ext; simp [F]]
      exact (Real.continuous_exp.comp (continuous_dualExponent h lam)).integrableOn_Ioc)
    (by
      rw [show F' 0 = fun s ↦ (-∑ i : Fin n, d i * dualBasis h i s) *
          Real.exp (dualExponent h lam s) from by ext; simp [F']]
      have hc_sum : Continuous fun s ↦ ∑ i : Fin n, d i * dualBasis h i s :=
        continuous_sum_univ fun i ↦ continuous_const.mul (continuous_dualBasis h i)
      exact (hc_sum.neg.mul
        (Real.continuous_exp.comp (continuous_dualExponent h lam))).aestronglyMeasurable)
    (by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs t ht ↦ ?_
      have hbas := fun i ↦ abs_dualBasis_le_one_add h i (Set.Ioc_subset_Icc_self hs)
      have h1 : |-∑ i : Fin n, d i * dualBasis h i s| ≤ C_d := by
        rw [abs_neg]; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbas i) (abs_nonneg _))
      have h2 : dualExponent h (lam + t • d) s ≤ B_lam + C_d := by
        rw [dualExponent_add hn, dualExponent_smul hn, dualExponent_eq_neg_sum hn,
          dualExponent_eq_neg_sum hn]
        have hla : |-(∑ i : Fin n, lam i * dualBasis h i s)| ≤ B_lam := by
          rw [abs_neg]; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbas i) (abs_nonneg _))
        have hda : |t * -(∑ i : Fin n, d i * dualBasis h i s)| ≤ C_d := by
          rw [abs_mul, abs_neg]
          exact (mul_le_mul (abs_le.mpr ⟨ht.1.le, ht.2.le⟩) (by simpa [abs_neg] using h1)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        linarith [(le_abs_self _).trans hla, (le_abs_self _).trans hda]
      dsimp only [F']; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le
        (Finset.sum_nonneg fun _ _ ↦ by positivity))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (ae_of_all _ fun s t _ ↦ by
      have hexp : ∀ u, F u s =
          Real.exp (dualExponent h lam s + u * (-∑ i, d i * dualBasis h i s)) := fun u ↦ by
        dsimp only [F]
        rw [dualExponent_add hn, dualExponent_smul hn]
        simp_rw [dualExponent_eq_neg_sum hn]
      simp_rw [hexp]
      have hd_aff : HasDerivAt (fun u ↦ dualExponent h lam s + u * (-∑ i, d i * dualBasis h i s))
          (-∑ i, d i * dualBasis h i s) t := by
        simpa using ((hasDerivAt_id t).mul_const (-∑ i, d i * dualBasis h i s)).const_add
          (dualExponent h lam s)
      simpa [F', dualExponent_add hn, dualExponent_smul hn, dualExponent_eq_neg_sum hn,
        mul_comm (Real.exp _)] using hd_aff.exp)
  simpa [F'] using hres.2

private lemma hasDerivAt_dualProfileObj {n : ℕ} (hn : 0 < n) (h α lam d : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ dualProfileObj h α (lam + t • d))
      (∑ i : Fin n, d i * ((1 - partialGainSum h i) * residualMean h α i -
        ∫ s in (0 : ℝ)..1, dualBasis h i s * maxEntropyPDF h lam s)) 0 := by
  have hrew : (fun t : ℝ ↦ dualProfileObj h α (lam + t • d)) = fun t ↦
      (∑ i : Fin n, (lam i + t * d i) * ((1 - partialGainSum h i) * residualMean h α i)) +
        Real.log (dualNormConst h (lam + t • d) 0) := by ext t; simp [dualProfileObj_def]
  rw [hrew]
  have hlin : HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin n, (lam i + t * d i) * ((1 - partialGainSum h i) * residualMean h α i))
      (∑ i : Fin n, d i * ((1 - partialGainSum h i) * residualMean h α i)) 0 := by
    have hsum : (fun t : ℝ ↦ ∑ i : Fin n, (lam i + t * d i) *
        ((1 - partialGainSum h i) * residualMean h α i)) = fun t ↦
        (∑ i : Fin n, lam i * ((1 - partialGainSum h i) * residualMean h α i)) +
        t * (∑ i : Fin n, d i * ((1 - partialGainSum h i) * residualMean h α i)) := by
      ext t; simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]; ring_nf
    rw [hsum]
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const
      (∑ i : Fin n, d i * ((1 - partialGainSum h i) * residualMean h α i))).const_add
      (∑ i : Fin n, lam i * ((1 - partialGainSum h i) * residualMean h α i))
    simpa using h1
  have hZ := (hasDerivAt_dualNormConst_zero hn h lam d).log (by
    simpa using (dualNormConst_zero_pos h lam).ne')
  have hlog_eq : (∫ s in (0 : ℝ)..1, (-∑ i : Fin n, d i * dualBasis h i s) *
      Real.exp (dualExponent h lam s)) / dualNormConst h (lam + (0 : ℝ) • d) 0 =
      -∑ i : Fin n, d i * ∫ s in (0 : ℝ)..1, dualBasis h i s * maxEntropyPDF h lam s := by
    simp only [zero_smul, add_zero, intervalIntegral.integral_of_le zero_le_one]
    rw [← integral_div]
    have hrew_int : (fun s : ℝ ↦ (-∑ i : Fin n, d i * dualBasis h i s) *
        Real.exp (dualExponent h lam s) / dualNormConst h lam 0) =ᵐ[volume.restrict (Set.Ioc 0 1)]
        fun s ↦ -∑ i : Fin n, d i * (dualBasis h i s * maxEntropyPDF h lam s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hpdf : maxEntropyPDF h lam s =
          Real.exp (dualExponent h lam s) / dualNormConst h lam 0 := by
        simp [maxEntropyPDF_def, hs.1.le, hs.2]
      rw [hpdf, neg_mul, neg_div, Finset.sum_mul, Finset.sum_div, neg_inj]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [integral_congr_ae hrew_int, integral_neg, integral_finsetSum]
    · simp_rw [integral_const_mul]
    · exact fun i _ ↦ (integrableOn_dualBasis_mul_maxEntropyPDF h lam i).const_mul _
  have htot := hlin.add hZ
  rw [hlog_eq] at htot
  convert htot using 1
  simp_rw [mul_sub, Finset.sum_sub_distrib]; ring

private lemma kkt_conditions_of_isMinOn {n : ℕ} (hn : 0 < n) {h α : Fin n → ℝ}
    {K : Set (Fin n → ℝ)} {lamStar : Fin n → ℝ}
    (hmin : ∀ lam ∈ K, dualProfileObj h α lamStar ≤ dualProfileObj h α lam)
    (hpos : ∀ i : Fin n, ∀ t : ℝ, 0 ≤ t → lamStar + t • Pi.single i 1 ∈ K)
    (htwo : ∀ i : Fin n, lamStar i ≠ 0 →
      ∃ r > 0, ∀ t : ℝ, |t| < r → lamStar + t • Pi.single i 1 ∈ K) :
    (∀ i : Fin n, ∫ s in (0 : ℝ)..1, dualBasis h i s * maxEntropyPDF h lamStar s ≤
      (1 - partialGainSum h i) * residualMean h α i) ∧
    shannonDiffEntropy (maxEntropyPDF h lamStar) = dualProfileObj h α lamStar := by
  have hge : ∀ i : Fin n, ∫ s in (0 : ℝ)..1, dualBasis h i s * maxEntropyPDF h lamStar s ≤
      (1 - partialGainSum h i) * residualMean h α i := fun i ↦ by
    have hderiv := hasDerivAt_dualProfileObj hn h α lamStar (Pi.single i 1)
    have hlim := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
    have hD0 := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦ by
      have ht0 : 0 < t := ht
      rw [slope_def_field, zero_smul, add_zero, sub_zero]
      exact div_nonneg (sub_nonneg.mpr (hmin _ (hpos i t ht0.le))) ht0.le)
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hD0
    linarith
  have hslack : ∀ i : Fin n, lamStar i * ∫ s in (0 : ℝ)..1, dualBasis h i s *
      maxEntropyPDF h lamStar s =
      lamStar i * ((1 - partialGainSum h i) * residualMean h α i) := fun i ↦ by
    by_cases h0 : lamStar i = 0
    · simp [h0]
    · obtain ⟨r, hr, hboth⟩ := htwo i h0
      have hderiv := hasDerivAt_dualProfileObj hn h α lamStar (Pi.single i 1)
      have hlimL := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_lt (Set.mem_Iio.mp ht))
      have hDle := le_of_tendsto hlimL (by
        filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hr)] with t ht
        rw [slope_def_field, zero_smul, add_zero, sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (hmin _ (hboth t (abs_lt.mpr ⟨ht.1, by linarith [ht.2]⟩)))) ht.2.le)
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at hDle
      have heq : ∫ s in (0 : ℝ)..1, dualBasis h i s * maxEntropyPDF h lamStar s =
          (1 - partialGainSum h i) * residualMean h α i := le_antisymm (hge i) (by linarith)
      rw [heq]
  refine ⟨hge, ?_⟩
  rw [shannonDiffEntropy_maxEntropyPDF hn h lamStar, dualProfileObj_def, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ hslack i

/-- Existence of KKT-optimal maximum-entropy distribution for the EC-OIC (`α₀ < 1`). -/
theorem exists_maxEntropyMeasure_ec {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsStrictOrderedIntensity α) (hα0 : α ⟨0, hh.pos_dim⟩ < 1) :
    ∃ lamStar ∈ ecDualCone n,
      let μ := maxEntropyMeasure h lamStar
      IsUnitSupportLaw μ ∧
      (∫ s, s ∂μ = ∑ k : Fin n, h k * α k) ∧
      (∀ k : ℕ, 1 ≤ k → k < n →
        stopLossIntegral μ (partialGainSum h k) ≤ (1 - partialGainSum h k) * residualMean h α k) ∧
      shannonDiffEntropy (maxEntropyPDF h lamStar) = gammaE h α := by
  have hn := hh.pos_dim
  obtain ⟨lamStar, hlamStar, hmin, hopt⟩ := exists_isMinOn_dualProfileObj_ec hh hα hα0
  have hpos : ∀ i : Fin n, ∀ t : ℝ, 0 ≤ t → lamStar + t • Pi.single i 1 ∈ ecDualCone n :=
    fun i t ht j hj ↦ by
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs with hji
      · subst hji; linarith [hlamStar j hj]
      · simpa using hlamStar j hj
  have htwo : ∀ i : Fin n, lamStar i ≠ 0 →
      ∃ r > 0, ∀ t : ℝ, |t| < r → lamStar + t • Pi.single i 1 ∈ ecDualCone n := fun i hi ↦ by
    by_cases hi0 : (i : ℕ) = 0
    · refine ⟨1, one_pos, fun t _ j hj ↦ ?_⟩
      have hne : j ≠ i := fun hji ↦ by rw [hji, hi0] at hj; exact lt_irrefl _ hj
      simp [hne, hlamStar j hj]
    · have hpos_lam : 0 < lamStar i := lt_of_le_of_ne (hlamStar i (Nat.pos_of_ne_zero hi0)) hi.symm
      refine ⟨lamStar i, hpos_lam, fun t ht j hj ↦ ?_⟩
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs with hji
      · subst hji; linarith [(abs_lt.mp ht).1]
      · simpa using hlamStar j hj
  obtain ⟨hge, hent⟩ := kkt_conditions_of_isMinOn hn hmin hpos htwo
  refine ⟨lamStar, hlamStar, isUnitSupportLaw_maxEntropyMeasure h lamStar, ?_, ?_, hent.trans hopt⟩
  · have heq0 : ∫ s in (0 : ℝ)..1, dualBasis h ⟨0, hn⟩ s * maxEntropyPDF h lamStar s =
        (1 - partialGainSum h 0) * residualMean h α 0 := by
      have hderiv := hasDerivAt_dualProfileObj hn h α lamStar (Pi.single ⟨0, hn⟩ 1)
      have hlimL := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_lt (Set.mem_Iio.mp ht))
      have hDle := le_of_tendsto hlimL (eventually_nhdsWithin_of_forall fun t ht ↦ by
        have ht0 : t < 0 := ht
        rw [slope_def_field, zero_smul, add_zero, sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmin _ fun j hj ↦ by
          have hne : j ≠ ⟨0, hn⟩ := fun h0' ↦ by rw [h0'] at hj; exact lt_irrefl _ hj
          simp [hne, hlamStar j hj])) ht0.le)
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at hDle
      exact le_antisymm (hge ⟨0, hn⟩) (by linarith)
    rw [integral_maxEntropyMeasure_eq,
      show (fun s ↦ s * maxEntropyPDF h lamStar s) =
        fun s ↦ dualBasis h ⟨0, hn⟩ s * maxEntropyPDF h lamStar s from by simp [dualBasis_def],
      heq0, partialGainSum_zero, sub_zero, one_mul, residualMean_zero hh α]
  · intro k hk1 hkn
    have hunit := isUnitSupportLaw_maxEntropyMeasure h lamStar
    rw [stopLossIntegral_eq_integral_posPart hunit (partialGainSum_le_one hh k),
      integral_maxEntropyMeasure_eq]
    have heqb : (fun s ↦ max (s - partialGainSum h k) 0 * maxEntropyPDF h lamStar s) =
        fun s ↦ dualBasis h ⟨k, hkn⟩ s * maxEntropyPDF h lamStar s := by
      ext s; simp [dualBasis_def, Nat.ne_of_gt hk1]
    rw [heqb]; exact hge ⟨k, hkn⟩

/-- Existence of KKT-optimal maximum-entropy distribution for the BC-OIC. -/
theorem exists_maxEntropyMeasure_bc {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsStrictOrderedIntensity α) :
    ∃ lamStar ∈ bcDualCone n,
      let μ := maxEntropyMeasure h lamStar
      IsUnitSupportLaw μ ∧
      (∀ k : ℕ, k < n →
        stopLossIntegral μ (partialGainSum h k) ≤ (1 - partialGainSum h k) * residualMean h α k) ∧
      shannonDiffEntropy (maxEntropyPDF h lamStar) = gammaB h α := by
  have hn := hh.pos_dim
  obtain ⟨lamStar, hlamStar, hmin, hopt⟩ := exists_isMinOn_dualProfileObj_bc hh hα
  have hpos : ∀ i : Fin n, ∀ t : ℝ, 0 ≤ t → lamStar + t • Pi.single i 1 ∈ bcDualCone n :=
    fun i t ht j ↦ by
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> linarith [hlamStar j]
  have htwo : ∀ i : Fin n, lamStar i ≠ 0 →
      ∃ r > 0, ∀ t : ℝ, |t| < r → lamStar + t • Pi.single i 1 ∈ bcDualCone n := fun i hi ↦ by
    have hpos_lam : 0 < lamStar i := lt_of_le_of_ne (hlamStar i) hi.symm
    refine ⟨lamStar i, hpos_lam, fun t ht j ↦ ?_⟩
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with hji
    · subst hji; linarith [(abs_lt.mp ht).1]
    · simpa using hlamStar j
  obtain ⟨hge, hent⟩ := kkt_conditions_of_isMinOn hn hmin hpos htwo
  refine ⟨lamStar, hlamStar, isUnitSupportLaw_maxEntropyMeasure h lamStar, ?_, hent.trans hopt⟩
  intro k hk
  have hunit := isUnitSupportLaw_maxEntropyMeasure h lamStar
  rw [stopLossIntegral_eq_integral_posPart hunit (partialGainSum_le_one hh k),
    integral_maxEntropyMeasure_eq]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have heq0 : (fun s ↦ max (s - partialGainSum h 0) 0 * maxEntropyPDF h lamStar s) =ᵐ[volume]
        fun s ↦ dualBasis h ⟨0, hn⟩ s * maxEntropyPDF h lamStar s := ae_of_all _ fun s ↦ by
      dsimp only
      by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
      · rw [show dualBasis h ⟨0, hn⟩ s = s by simp [dualBasis_def],
          partialGainSum_zero, sub_zero, max_eq_left hs.1]
      · simp [maxEntropyPDF_def, hs]
    rw [intervalIntegral.integral_of_le zero_le_one,
      integral_congr_ae (ae_restrict_of_ae heq0), ← intervalIntegral.integral_of_le zero_le_one]
    exact hge ⟨0, hn⟩
  · have heqb : (fun s ↦ max (s - partialGainSum h k) 0 * maxEntropyPDF h lamStar s) =
        fun s ↦ dualBasis h ⟨k, hk⟩ s * maxEntropyPDF h lamStar s := by
      ext s; simp [dualBasis_def, Nat.ne_of_gt hk0]
    rw [heqb]; exact hge ⟨k, hk⟩

/-! ### Boundary Case `α₀ = 1` Reduction (`2 ≤ n`) -/

/-- Normalized tail gain vector `(h₁, ..., h_{n-1}) / (1 - h₀)` for `n ≥ 2`. -/
noncomputable def tailGain {n : ℕ} (h : Fin n → ℝ) (j : Fin (n - 1)) : ℝ :=
  h ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ / (1 - if hn : 0 < n then h ⟨0, hn⟩ else 0)

/-- Tail intensity vector `(α₁, ..., α_{n-1})` for `n ≥ 2`. -/
def tailIntensity {n : ℕ} (α : Fin n → ℝ) (j : Fin (n - 1)) : ℝ :=
  α ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩

private lemma sum_fin_split_zero {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i = f ⟨0, hn⟩ + ∑ j : Fin (n - 1),
      f ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Fin.sum_univ_succ]
  congr 1

lemma isGainVector_tailGain {n : ℕ} (hn : 2 ≤ n) {h : Fin n → ℝ} (hh : IsGainVector h) :
    IsGainVector (tailGain h) := by
  have hn0 : 0 < n := by omega
  have h1 : 1 - h ⟨0, hn0⟩ = ∑ j : Fin (n - 1),
      h ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ := by
    have hs := sum_fin_split_zero (by omega : 1 ≤ n) h
    rw [hh.sum_eq_one] at hs; linarith
  have hpos_r : 0 < 1 - h ⟨0, hn0⟩ := by
    rw [h1]
    exact Finset.sum_pos (fun j _ ↦ hh.pos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine isGainVector_iff.mpr ⟨fun j ↦ ?_, ?_⟩
  · dsimp only [tailGain]; rw [dite_eq_left hn0]; exact div_pos (hh.pos _) hpos_r
  · dsimp only [tailGain]; simp_rw [dite_eq_left hn0]
    rw [← Finset.sum_div, ← h1, div_self hpos_r.ne']

lemma isStrictOrderedIntensity_tailIntensity {n : ℕ} (_hn : 2 ≤ n) {α : Fin n → ℝ}
    (hα : IsStrictOrderedIntensity α) : IsStrictOrderedIntensity (tailIntensity α) :=
  isStrictOrderedIntensity_iff.mpr ⟨fun j ↦
      (isStrictOrderedIntensity_iff.mp hα).1 ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩,
    fun i j hij ↦ hα.strictAnti (show (⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin n) <
      ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ from Nat.succ_lt_succ hij)⟩

/-- Exact reduction of `gammaE` when `α₀ = 1` and `2 ≤ n`:
`γ_E(h, α) = γ_E(tailGain h, tailIntensity α) + log (1 - h₀)`. -/
theorem gammaE_eq_tail_of_first_eq_one {n : ℕ} (hn : 2 ≤ n) {h α : Fin n → ℝ}
    (hh : IsGainVector h) (hα : IsStrictOrderedIntensity α) (hα0 : α ⟨0, by omega⟩ = 1) :
    gammaE h α = gammaE (tailGain h) (tailIntensity α) + Real.log (1 - h ⟨0, by omega⟩) := by
  have hn0 : 0 < n := by omega
  let h0 := h ⟨0, hn0⟩
  let r := 1 - h0
  let h' := tailGain h
  let α' := tailIntensity α
  have hh' := isGainVector_tailGain hn hh
  have hα' := isStrictOrderedIntensity_tailIntensity hn hα
  have htail_eq : ∀ j : Fin (n - 1), h' j = h ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ / r :=
    fun j ↦ by dsimp only [h', tailGain]; rw [dite_eq_left hn0]
  have hr_pos : 0 < r := by
    have hpos1 := one_sub_partialGainSum_pos hh (show 1 < n by omega)
    have hpgs1 : partialGainSum h 1 = h ⟨0, hn0⟩ := by
      rw [partialGainSum_succ_of_lt h (by omega), partialGainSum_zero, zero_add]
    rw [hpgs1] at hpos1
    exact hpos1
  have hPGS : ∀ k : ℕ, partialGainSum h (k + 1) = h0 + r * partialGainSum h' k := fun k ↦ by
    rw [partialGainSum_def, sum_fin_split_zero (by omega : 1 ≤ n), partialGainSum_def,
      Finset.mul_sum]
    simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_lt_add_iff_right]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [htail_eq j]
    split_ifs <;> [exact (mul_div_cancel₀ _ hr_pos.ne').symm; exact (mul_zero r).symm]
  let C : ∀ {m : ℕ}, (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ :=
    fun g β i ↦ (1 - partialGainSum g i) * residualMean g β i
  have hC0 : C h α ⟨0, hn0⟩ = h0 + r * C h' α' ⟨0, by omega⟩ := by
    dsimp only [C]; rw [residualMean_mul hh α 0, residualMean_mul hh' α' 0,
      sum_fin_split_zero (by omega : 1 ≤ n), Finset.mul_sum]
    simp only [Nat.zero_le, ↓reduceIte, hα0, mul_one]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change h ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ * α ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ =
      r * (h' j * α' j)
    rw [htail_eq j]; dsimp only [α', tailIntensity]; field_simp [hr_pos.ne']
  have hCj : ∀ j : Fin (n - 1), C h α ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ =
      r * C h' α' j := fun j ↦ by
    dsimp only [C]
    rw [residualMean_mul hh α (j.1 + 1), residualMean_mul hh' α' j.1,
      sum_fin_split_zero (by omega : 1 ≤ n), Finset.mul_sum]
    have hnot : ¬ ((j : ℕ) + 1 ≤ 0) := Nat.not_succ_le_zero _
    simp only [ite_eq_right hnot, zero_add, Nat.add_le_add_iff_right]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (if j.1 ≤ k.1 then h ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩ *
        α ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩ else 0) =
      r * (if j.1 ≤ k.1 then h' k * α' k else 0)
    rw [htail_eq k]; dsimp only [α', tailIntensity]
    split_ifs <;> [field_simp [hr_pos.ne']; exact (mul_zero r).symm]
  let mapLam : (Fin n → ℝ) → (Fin (n - 1) → ℝ) := fun lam j ↦
    if (j : ℕ) = 0 then r * (lam ⟨0, hn0⟩ + lam ⟨1, by omega⟩)
    else r * lam ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩
  have hmap_cone : ∀ lam ∈ ecDualCone n, mapLam lam ∈ ecDualCone (n - 1) := fun lam hlam j hj ↦ by
    simp only [mapLam, ite_eq_right (Nat.ne_of_gt hj)]
    exact mul_nonneg hr_pos.le (hlam ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ (by positivity))
  have hlin_eq : ∀ lam : Fin n → ℝ,
      ∑ i : Fin n, lam i * C h α i =
        lam ⟨0, hn0⟩ * h0 + ∑ j : Fin (n - 1), mapLam lam j * C h' α' j :=
    fun lam ↦ by
      rw [sum_fin_split_zero (by omega : 1 ≤ n), sum_fin_split_zero (by omega : 1 ≤ n - 1),
        sum_fin_split_zero (by omega : 1 ≤ n - 1)]
      rw [hC0]
      have h0_eq : mapLam lam ⟨0, by omega⟩ = r * (lam ⟨0, hn0⟩ + lam ⟨1, by omega⟩) := by
        simp [mapLam]
      have h1_eq : C h α ⟨1, by omega⟩ = r * C h' α' ⟨0, by omega⟩ := hCj ⟨0, by omega⟩
      have hrest : ∑ k : Fin (n - 1 - 1), lam ⟨(k.1 + 1) + 1, by omega⟩ *
            C h α ⟨(k.1 + 1) + 1, by omega⟩ =
          ∑ k : Fin (n - 1 - 1), mapLam lam ⟨k.1 + 1, by omega⟩ * C h' α' ⟨k.1 + 1, by omega⟩ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hmk : mapLam lam ⟨k.1 + 1, by omega⟩ = r * lam ⟨(k.1 + 1) + 1, by omega⟩ := by
          simp [mapLam]
        rw [hmk, hCj ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩]; ring
      rw [h0_eq, h1_eq, hrest]; ring
  have hexp_shift : ∀ (lam : Fin n → ℝ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      dualExponent h lam (h0 + r * t) = -lam ⟨0, hn0⟩ * h0 + dualExponent h' (mapLam lam) t :=
    fun lam t ht ↦ by
      rw [dualExponent_eq_neg_sum hn0, dualExponent_eq_neg_sum (by omega : 0 < n - 1),
        sum_fin_split_zero (by omega : 1 ≤ n), sum_fin_split_zero (by omega : 1 ≤ n - 1),
        sum_fin_split_zero (by omega : 1 ≤ n - 1)]
      have h0_nn : 0 ≤ h0 + r * t := add_nonneg (hh.pos _).le (mul_nonneg hr_pos.le ht.1)
      have hb0 : dualBasis h ⟨0, hn0⟩ (h0 + r * t) = h0 + r * t := by simp [dualBasis_def]
      have hb1 : dualBasis h ⟨1, by omega⟩ (h0 + r * t) = r * t := by
        rw [dualBasis_eq_posPart h _ h0_nn, hPGS 0, partialGainSum_zero, mul_zero, add_zero,
          add_sub_cancel_left, max_eq_left (mul_nonneg hr_pos.le ht.1)]
      have hb0' : dualBasis h' ⟨0, by omega⟩ t = t := by simp [dualBasis_def]
      have hmap0 : mapLam lam ⟨0, by omega⟩ = r * (lam ⟨0, hn0⟩ + lam ⟨1, by omega⟩) := by
        simp [mapLam]
      have hrest : ∑ k : Fin (n - 1 - 1), lam ⟨(k.1 + 1) + 1, by omega⟩ *
            dualBasis h ⟨(k.1 + 1) + 1, by omega⟩ (h0 + r * t) =
          ∑ k : Fin (n - 1 - 1), mapLam lam ⟨k.1 + 1, by omega⟩ *
            dualBasis h' ⟨k.1 + 1, by omega⟩ t := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hmk : mapLam lam ⟨k.1 + 1, by omega⟩ = r * lam ⟨(k.1 + 1) + 1, by omega⟩ := by
          simp [mapLam]
        rw [hmk, dualBasis_eq_posPart h _ h0_nn, dualBasis_eq_posPart h' _ ht.1, hPGS (k.1 + 1)]
        rw [show h0 + r * t - (h0 + r * partialGainSum h' (k.1 + 1)) =
            r * (t - partialGainSum h' (k.1 + 1)) by ring,
          show (0 : ℝ) = r * 0 by ring, ← mul_max_of_nonneg _ _ hr_pos.le]
        ring
      rw [hb0, hb1, hb0', hmap0, hrest]; ring
  have hexp_left : ∀ (lam : Fin n → ℝ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) h0 →
      dualExponent h lam s = -lam ⟨0, hn0⟩ * s := fun lam s hs ↦ by
    rw [dualExponent_def, dite_eq_left hn0]
    have hsum0 : (∑ i : Fin n,
        if 1 ≤ (i : ℕ) then lam i * max (s - partialGainSum h i) 0 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        split_ifs with hi
        · have hle : h0 ≤ partialGainSum h i := by
            have := monotone_partialGainSum (fun j ↦ (hh.pos j).le) hi
            rwa [hPGS 0, partialGainSum_zero, mul_zero, add_zero] at this
          rw [max_eq_right (by linarith [hs.2]), mul_zero]
        · rfl
    rw [hsum0]; ring
  have hZ_eq : ∀ lam : Fin n → ℝ,
      Real.exp (lam ⟨0, hn0⟩ * h0) * dualNormConst h lam 0 =
        (∫ u in (0 : ℝ)..h0, Real.exp (lam ⟨0, hn0⟩ * u)) +
          r * dualNormConst h' (mapLam lam) 0 := fun lam ↦ by
    rw [dualNormConst_zero_eq_integral, dualNormConst_zero_eq_integral]
    have hcont : Continuous fun s ↦ Real.exp (dualExponent h lam s) :=
      Real.continuous_exp.comp (continuous_dualExponent h lam)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable 0 h0) (hcont.intervalIntegrable h0 1)
    have hI1 : Real.exp (lam ⟨0, hn0⟩ * h0) * ∫ s in (0 : ℝ)..h0, Real.exp (dualExponent h lam s) =
        ∫ u in (0 : ℝ)..h0, Real.exp (lam ⟨0, hn0⟩ * u) := by
      have hc1 : ∫ s in (0 : ℝ)..h0, Real.exp (dualExponent h lam s) =
          ∫ s in (0 : ℝ)..h0, Real.exp (-lam ⟨0, hn0⟩ * s) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le (hh.pos _).le] at hs; rw [hexp_left lam s hs]
      rw [hc1, ← intervalIntegral.integral_const_mul]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun u ↦ Real.exp (lam ⟨0, hn0⟩ * u)) h0 (a := 0) (b := h0)
      simp only [sub_zero, sub_self] at hsub
      rw [← hsub]
      exact intervalIntegral.integral_congr fun s _ ↦ by rw [← Real.exp_add]; ring_nf
    have hI2 : Real.exp (lam ⟨0, hn0⟩ * h0) * ∫ s in h0..1, Real.exp (dualExponent h lam s) =
        r * ∫ t in (0 : ℝ)..1, Real.exp (dualExponent h' (mapLam lam) t) := by
      have hsc : ∫ t in (0 : ℝ)..1, Real.exp (dualExponent h lam (h0 + r * t)) =
          r⁻¹ * ∫ s in h0..1, Real.exp (dualExponent h lam s) := by
        have hcomp1 := intervalIntegral.integral_comp_mul_left
          (fun u ↦ Real.exp (dualExponent h lam (h0 + u))) (a := 0) (b := 1) hr_pos.ne'
        have hcomp2 := intervalIntegral.integral_comp_add_left
          (fun s ↦ Real.exp (dualExponent h lam s)) h0 (a := 0) (b := r)
        simp only [mul_zero, mul_one, smul_eq_mul, add_zero] at hcomp1 hcomp2
        rw [show h0 + r = 1 by dsimp only [r]; ring] at hcomp2
        rw [hcomp1, hcomp2]
      have hcongr : ∫ t in (0 : ℝ)..1, Real.exp (dualExponent h lam (h0 + r * t)) =
          Real.exp (-lam ⟨0, hn0⟩ * h0) *
            ∫ t in (0 : ℝ)..1, Real.exp (dualExponent h' (mapLam lam) t) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at ht
        rw [hexp_shift lam t ht, Real.exp_add]
      have h1 : ∫ s in h0..1, Real.exp (dualExponent h lam s) =
          r * (Real.exp (-lam ⟨0, hn0⟩ * h0) *
            ∫ t in (0 : ℝ)..1, Real.exp (dualExponent h' (mapLam lam) t)) := by
        rw [← hcongr, hsc, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
      rw [h1, show Real.exp (lam ⟨0, hn0⟩ * h0) * (r * (Real.exp (-lam ⟨0, hn0⟩ * h0) *
          ∫ t in (0 : ℝ)..1, Real.exp (dualExponent h' (mapLam lam) t))) =
          r * ((Real.exp (lam ⟨0, hn0⟩ * h0) * Real.exp (-lam ⟨0, hn0⟩ * h0)) *
            ∫ t in (0 : ℝ)..1, Real.exp (dualExponent h' (mapLam lam) t)) by ring,
        ← Real.exp_add, show lam ⟨0, hn0⟩ * h0 + -lam ⟨0, hn0⟩ * h0 = 0 by ring,
        Real.exp_zero, one_mul]
    calc Real.exp (lam ⟨0, hn0⟩ * h0) * ∫ s in (0 : ℝ)..1, Real.exp (dualExponent h lam s)
        = Real.exp (lam ⟨0, hn0⟩ * h0) *
            ((∫ s in (0 : ℝ)..h0, Real.exp (dualExponent h lam s)) +
              ∫ s in h0..1, Real.exp (dualExponent h lam s)) := by rw [← hsplit]
      _ = Real.exp (lam ⟨0, hn0⟩ * h0) * (∫ s in (0 : ℝ)..h0, Real.exp (dualExponent h lam s)) +
            Real.exp (lam ⟨0, hn0⟩ * h0) * (∫ s in h0..1, Real.exp (dualExponent h lam s)) :=
          mul_add _ _ _
      _ = (∫ u in (0 : ℝ)..h0, Real.exp (lam ⟨0, hn0⟩ * u)) +
            r * ∫ t in (0 : ℝ)..1, Real.exp (dualExponent h' (mapLam lam) t) := by rw [hI1, hI2]
  have hobj_eq : ∀ lam : Fin n → ℝ,
      dualProfileObj h α lam = (∑ j : Fin (n - 1), mapLam lam j * C h' α' j) +
        Real.log ((∫ u in (0 : ℝ)..h0, Real.exp (lam ⟨0, hn0⟩ * u)) +
          r * dualNormConst h' (mapLam lam) 0) := fun lam ↦ by
    rw [dualProfileObj_def, hlin_eq lam, add_assoc]
    have hlog := congrArg Real.log (hZ_eq lam)
    rw [Real.log_mul (Real.exp_pos _).ne' (dualNormConst_zero_pos h lam).ne', Real.log_exp] at hlog
    linarith [hlog]
  have hlb_all : ∀ lam ∈ ecDualCone n,
      gammaE h' α' + Real.log r ≤ dualProfileObj h α lam := fun lam hlam ↦ by
    have hIpos : 0 < ∫ u in (0 : ℝ)..h0, Real.exp (lam ⟨0, hn0⟩ * u) := by
      have hh0_pos : 0 < h0 := hh.pos _
      rw [intervalIntegral.integral_of_le hh0_pos.le]
      refine (setIntegral_pos_iff_support_of_nonneg_ae (μ := (volume : Measure ℝ))
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (lam ⟨0, hn0⟩ * u)).integrableOn_Ioc).mpr ?_
      have hs : Function.support (fun u ↦ Real.exp (lam ⟨0, hn0⟩ * u)) ∩ Set.Ioc 0 h0 =
          Set.Ioc 0 h0 := by ext u; simp [(Real.exp_pos _).ne']
      rw [hs, Real.volume_Ioc]; simp [hh0_pos]
    have hle_log := Real.log_le_log (mul_pos hr_pos (dualNormConst_zero_pos h' (mapLam lam)))
      (by linarith : r * dualNormConst h' (mapLam lam) 0 ≤
        (∫ u in (0 : ℝ)..h0, Real.exp (lam ⟨0, hn0⟩ * u)) + r * dualNormConst h' (mapLam lam) 0)
    rw [Real.log_mul hr_pos.ne' (dualNormConst_zero_pos h' (mapLam lam)).ne'] at hle_log
    have hlow : gammaE h' α' ≤ dualProfileObj h' α' (mapLam lam) := by
      obtain ⟨μStar, _, hmin, heq⟩ := exists_isMinOn_dualProfileObj_ec hh' hα'
        (show α' ⟨0, by omega⟩ < 1 by
          rw [← hα0]; exact hα.strictAnti (show (⟨0, hn0⟩ : Fin n) < ⟨1, by omega⟩ by
            exact Nat.zero_lt_one))
      exact heq ▸ hmin (mapLam lam) (hmap_cone lam hlam)
    rw [hobj_eq lam]
    have hdp : dualProfileObj h' α' (mapLam lam) =
        (∑ j : Fin (n - 1), mapLam lam j * C h' α' j) +
          Real.log (dualNormConst h' (mapLam lam) 0) :=
      dualProfileObj_def h' α' (mapLam lam)
    linarith
  have hbdd : BddBelow (dualProfileObj h α '' ecDualCone n) :=
    ⟨gammaE h' α' + Real.log r, by rintro _ ⟨lam, hlam, rfl⟩; exact hlb_all lam hlam⟩
  rw [gammaE_eq_sInf_dualProfileObj hh α]
  refine le_antisymm ?_ (le_csInf ⟨_, ⟨0, fun _ _ ↦ le_rfl, rfl⟩⟩
    (by rintro _ ⟨lam, hlam, rfl⟩; exact hlb_all lam hlam))
  obtain ⟨μStar, hμStar, _, hμStar_eq⟩ := exists_isMinOn_dualProfileObj_ec hh' hα'
    (show α' ⟨0, by omega⟩ < 1 by
      rw [← hα0]; exact hα.strictAnti (show (⟨0, hn0⟩ : Fin n) < ⟨1, by omega⟩ by
        exact Nat.zero_lt_one))
  let j0 : Fin (n - 1) := ⟨0, by omega⟩
  let M₀ : ℝ := max 1 (-μStar j0 / r)
  let lamM : ℝ → Fin n → ℝ := fun M i ↦
    if (i : ℕ) = 0 then -M
    else if (i : ℕ) = 1 then M + μStar j0 / r
    else μStar ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ / r
  have hlamM_cone : ∀ M ≥ M₀, lamM M ∈ ecDualCone n := fun M hM i hi ↦ by
    dsimp only [lamM]; split_ifs with hi0 hi1
    · omega
    · have hleM : -(μStar j0 / r) ≤ M := by
        rw [← neg_div]; exact (le_max_right _ _).trans hM
      linarith
    · have him1 : (i : ℕ) - 1 < n - 1 := by have := i.isLt; omega
      have him1_pos : 0 < (⟨(i : ℕ) - 1, him1⟩ : Fin (n - 1)).1 := by dsimp; omega
      exact div_nonneg (hμStar ⟨(i : ℕ) - 1, him1⟩ him1_pos) hr_pos.le
  have hmap_lamM : ∀ M : ℝ, mapLam (lamM M) = μStar := fun M ↦ by
    ext j; dsimp only [mapLam]; by_cases hj0 : (j : ℕ) = 0
    · rw [ite_eq_left hj0, show j = j0 from Fin.ext hj0]
      have hL0 : lamM M ⟨0, hn0⟩ = -M := by simp [lamM]
      have hL1 : lamM M ⟨1, by omega⟩ = M + μStar j0 / r := by simp [lamM]
      rw [hL0, hL1]; field_simp [hr_pos.ne']; ring
    · rw [ite_eq_right hj0]
      have hj_lt := j.isLt
      have hj1 : (⟨j.1 + 1, Nat.add_lt_of_lt_sub hj_lt⟩ : Fin n).1 ≠ 0 := by dsimp; omega
      have hj2 : (⟨j.1 + 1, Nat.add_lt_of_lt_sub hj_lt⟩ : Fin n).1 ≠ 1 := by dsimp; omega
      have hLj : lamM M ⟨j.1 + 1, Nat.add_lt_of_lt_sub hj_lt⟩ =
          μStar ⟨(j.1 + 1) - 1, by omega⟩ / r := by
        dsimp only [lamM]; rw [ite_eq_right hj1, ite_eq_right hj2]
      rw [hLj, mul_div_cancel₀ _ hr_pos.ne']
      congr 1
  have hI_tendsto : Tendsto (fun M : ℝ ↦ ∫ u in (0 : ℝ)..h0, Real.exp (-M * u)) atTop (𝓝 0) := by
    have h0_eq : ∀ᶠ M in atTop, ∫ u in (0 : ℝ)..h0, Real.exp (-M * u) =
        (1 - Real.exp (-M * h0)) / M := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
      have hc : ∫ u in (0 : ℝ)..h0, Real.exp (-M * u) =
          ∫ u in (0 : ℝ)..h0, Real.exp (-(M * u)) := by
        exact intervalIntegral.integral_congr fun u _ ↦ by ring_nf
      rw [hc, integral_exp_sub_mul_of_pos (hh.pos _) M,
        zetaFun_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr hM.ne') (hh.pos _).ne')]
      have hh0_pos : 0 < h ⟨0, hn0⟩ := hh.pos _; dsimp only [h0]
      field_simp [hM.ne', hh0_pos.ne']; ring_nf
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id) ?_ ?_
    · filter_upwards [h0_eq, eventually_gt_atTop (0 : ℝ)] with M hM hM0
      rw [hM]; exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM0.le) (hh.pos _).le))) hM0.le
    · filter_upwards [h0_eq, eventually_gt_atTop (0 : ℝ)] with M hM hM0
      rw [hM]; exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-M * h0)]) hM0.le
  have hobj_tendsto : Tendsto (fun M : ℝ ↦ dualProfileObj h α (lamM M)) atTop
      (𝓝 (dualProfileObj h' α' μStar + Real.log r)) := by
    have hrew : (fun M : ℝ ↦ dualProfileObj h α (lamM M)) = fun M ↦
        (∑ j : Fin (n - 1), μStar j * C h' α' j) +
          Real.log ((∫ u in (0 : ℝ)..h0, Real.exp (-M * u)) + r * dualNormConst h' μStar 0) := by
      ext M; rw [hobj_eq, hmap_lamM]; rfl
    rw [hrew, dualProfileObj_def, add_assoc]
    refine tendsto_const_nhds.add ?_
    have hlog_add : Real.log (r * dualNormConst h' μStar 0) =
        Real.log (dualNormConst h' μStar 0) + Real.log r := by
      rw [Real.log_mul hr_pos.ne' (dualNormConst_zero_pos h' μStar).ne', add_comm]
    rw [← hlog_add]
    exact (Real.continuousAt_log
      (mul_pos hr_pos (dualNormConst_zero_pos h' μStar)).ne').tendsto.comp
      (by simpa using hI_tendsto.add tendsto_const_nhds)
  rw [← hμStar_eq]
  exact ge_of_tendsto hobj_tendsto (by
    filter_upwards [eventually_ge_atTop M₀] with M hM
    exact csInf_le hbdd ⟨lamM M, hlamM_cone M hM, rfl⟩)

end Papers.arxiv_2111_11637

end
