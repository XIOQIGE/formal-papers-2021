module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jianjun Jin and Shuan Tang, "Generalized Hilbert series operators", arXiv:2104.04949 (v1; Filomat
35 (2021), no. 13, 4577-4586), https://arxiv.org/abs/2104.04949. Original paper copyright (c) 2021
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.List.TFAE
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2104_04949.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Papers.arxiv_2104_04949.AuxEstimates
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Boundedness Characterization of Generalized Hilbert Series Operators

This module formalizes the unboundedness of the classical Hilbert series operator
$H : l_\alpha^p \to l_\beta^p$ when $-1 < \alpha < \beta$, together with the complete
characterization of boundedness of generalized Hilbert series operators
$H_\mu : l_\alpha^p \to l_\beta^p$ via $[1 + (\beta - \alpha)/p]$-Carleson measures and power
decay of the moments $\mu[n]$.

## Main declarations

* `Papers.arxiv_2104_04949.exists_memWeightedLp_not_memWeightedLp_hilbertOp`,
  `Papers.arxiv_2104_04949.not_isBoundedGenHilbertOp_unitIcoVolume_of_lt`: unboundedness of the
  classical Hilbert operator $H : l_\alpha^p \to l_\beta^p$ for $p > 0$ and $-1 < \alpha < \beta$.
* `Papers.arxiv_2104_04949.HasMomentDecay`, `Papers.arxiv_2104_04949.hasMomentDecay_def`,
  `Papers.arxiv_2104_04949.hasMomentDecay_iff_isBigO`: moment decay $\mu[n] = O(n^{-s})$ and its
  equivalence with Mathlib's `Asymptotics.IsBigO`.
* `Papers.arxiv_2104_04949.borelMoment_eq_lintegral_tail`,
  `Papers.arxiv_2104_04949.IsSCarlesonMeasure.hasMomentDecay`,
  `Papers.arxiv_2104_04949.HasMomentDecay.isSCarlesonMeasure`,
  `Papers.arxiv_2104_04949.isSCarlesonMeasure_iff_hasMomentDecay`: layer-cake representation of
  moments and equivalence between $s$-Carleson measures and $s$-power moment decay for $s > 0$.
* `Papers.arxiv_2104_04949.weightedLpNorm_genHilbertOp_le_of_moment_le`,
  `Papers.arxiv_2104_04949.HasMomentDecay.isBoundedGenHilbertOp`: quantitative Schur/Hölder norm
  estimate and the implication `(3) ⇒ (1)`.
* `Papers.arxiv_2104_04949.IsBoundedGenHilbertOp.isSCarlesonMeasure`: necessity of the Carleson
  condition `(1) ⇒ (2)` for locally finite Borel measures, together with sharpness counterexamples
  `Papers.arxiv_2104_04949.isBoundedGenHilbertOp_top_dirac_zero` and
  `Papers.arxiv_2104_04949.not_isSCarlesonMeasure_top_dirac_zero`.
* `Papers.arxiv_2104_04949.tfae_isBoundedGenHilbertOp`,
  `Papers.arxiv_2104_04949.isBoundedGenHilbertOp_iff_isSCarlesonMeasure`,
  `Papers.arxiv_2104_04949.isBoundedGenHilbertOp_iff_hasMomentDecay`: full three-way equivalence
  and pairwise corollaries.
* `Papers.arxiv_2104_04949.isBoundedGenHilbertOp_unitIcoVolume_witness`,
  `Papers.arxiv_2104_04949.isBoundedGenHilbertOp_offDiag_witness`: concrete intended-domain
  witnesses in both the diagonal ($\alpha = \beta$) and off-diagonal ($\alpha \neq \beta$) regimes.

## Source correspondence

* `main.tex` (`arXiv:2104.04949v1`):
  - Section 1, lines 128–146 (Eq. (1.1)):
    `exists_memWeightedLp_not_memWeightedLp_hilbertOp`,
    `not_isBoundedGenHilbertOp_unitIcoVolume_of_lt`.
  - Section 1, lines 161–169, and Section 2, lines 202–266 (Theorem 1.3, Eq. (2.3)):
    `HasMomentDecay`, `borelMoment_eq_lintegral_tail`, `IsSCarlesonMeasure.hasMomentDecay`,
    `weightedLpNorm_genHilbertOp_le_of_moment_le`, `HasMomentDecay.isBoundedGenHilbertOp`,
    `IsBoundedGenHilbertOp.isSCarlesonMeasure`, `tfae_isBoundedGenHilbertOp`.
-/

public section

namespace Papers.arxiv_2104_04949

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Papers.arxiv_2104_04949

/-! ### Private Arithmetic and Summability Helpers -/

private def pnatEquivNat : ℕ+ ≃ ℕ where
  toFun n := (n : ℕ) - 1
  invFun k := ⟨k + 1, Nat.succ_pos k⟩
  left_inv n := PNat.eq (Nat.sub_add_cancel n.pos)
  right_inv k := Nat.add_sub_cancel k 1

private lemma pnatEquivNat_symm_coe (k : ℕ) :
    ((pnatEquivNat.symm k : ℕ+) : ℕ) = k + 1 := rfl

private lemma pnat_coe_pos (n : ℕ+) : (0 : ℝ) < (n : ℝ) := by
  exact_mod_cast n.pos

private lemma pnat_rpow_pos (n : ℕ+) (r : ℝ) : (0 : ℝ) < (n : ℝ) ^ r :=
  Real.rpow_pos_of_pos (pnat_coe_pos n) r

private lemma summable_pnat_rpow_iff {r : ℝ} :
    Summable (fun n : ℕ+ ↦ (n : ℝ) ^ r) ↔ r < -1 := by
  have hcomp : (fun n : ℕ+ ↦ (n : ℝ) ^ r) ∘ pnatEquivNat.symm =
      fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ r := by
    ext k
    rfl
  rw [← pnatEquivNat.symm.summable_iff, hcomp,
    summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ) ^ r) 1, Real.summable_nat_rpow]

private lemma summable_iff_tsum_ofReal_lt_top {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    Summable f ↔ (∑' i, ENNReal.ofReal (f i)) < ⊤ := by
  constructor
  · exact Summable.tsum_ofReal_lt_top
  · intro hlt
    have hnn : Summable (fun i ↦ (f i).toNNReal) := by
      rw [← ENNReal.tsum_coe_ne_top_iff_summable]
      simpa [ENNReal.ofReal] using hlt.ne
    refine (NNReal.summable_coe.mpr hnn).congr fun i ↦ ?_
    exact Real.coe_toNNReal (f i) (hf i)

private lemma one_sub_rpow_le_mul_one_sub {r b : ℝ} (hr : 0 < r) (hb0 : 1 / 2 ≤ b) (hb1 : b < 1) :
    1 - b ^ r ≤ r * max 1 ((1 / 2 : ℝ) ^ (r - 1)) * (1 - b) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ r) (Set.Icc b 1) :=
    continuousOn_id.rpow_const fun x hx ↦ Or.inl (by dsimp only [id]; linarith [hx.1])
  have hdiff : ∀ x ∈ Set.Ioo b 1, HasDerivAt (fun t : ℝ ↦ t ^ r) (r * x ^ (r - 1)) x :=
    fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1]))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ r)
    (fun x ↦ r * x ^ (r - 1)) hb1 hcont hdiff
  rw [Real.one_rpow] at hslope
  have h1b : 0 < 1 - b := sub_pos.mpr hb1
  have heq : 1 - b ^ r = r * c ^ (r - 1) * (1 - b) := by
    have := (eq_div_iff h1b.ne').mp hslope
    linarith
  rw [heq]
  have hc_pow : c ^ (r - 1) ≤ max 1 ((1 / 2 : ℝ) ^ (r - 1)) := by
    by_cases hr1 : 0 ≤ r - 1
    · exact (Real.rpow_le_one (by linarith [hc.1]) hc.2.le hr1).trans (le_max_left _ _)
    · push Not at hr1
      have hle : c ^ (r - 1) ≤ (1 / 2 : ℝ) ^ (r - 1) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (hb0.trans hc.1.le) hr1.le
      exact hle.trans (le_max_right _ _)
  gcongr

private lemma integrableOn_Ioi_add_inv_mul_rpow {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    IntegrableOn (fun t : ℝ ↦ (c + t)⁻¹ * t ^ (-γ)) (Set.Ioi (1 : ℝ)) := by
  have hint_pow : IntegrableOn (fun t : ℝ ↦ t ^ (-1 - γ)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine hint_pow.mono' ?_ ?_
  · have h1 : ContinuousOn (fun t : ℝ ↦ (c + t)⁻¹) (Set.Ioi (1 : ℝ)) :=
      (continuousOn_const.add continuousOn_id).inv₀ fun t ht ↦ by
        change c + t ≠ 0
        linarith [Set.mem_Ioi.mp ht]
    have h2 : ContinuousOn (fun t : ℝ ↦ t ^ (-γ)) (Set.Ioi (1 : ℝ)) :=
      continuousOn_id.rpow_const fun t ht ↦ Or.inl (by change t ≠ 0; linarith [Set.mem_Ioi.mp ht])
    exact (h1.mul h2).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (c + t)⁻¹ * t ^ (-γ)
        ≤ t⁻¹ * t ^ (-γ) := by gcongr; linarith
      _ = t ^ (-1 - γ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add ht0, show (-1 : ℝ) + -γ = -1 - γ by ring]

private lemma hilbertOp_power_lower_bound {γ c₀ : ℝ} (hγ : 0 < γ) (hc₀ : 0 < c₀) (m : ℕ+) :
    c₀ * (∫ t in Set.Ioi (1 : ℝ), (1 + t)⁻¹ * t ^ (-γ)) * (m : ℝ) ^ (-γ) ≤
      hilbertOp (fun n : ℕ+ ↦ c₀ * (n : ℝ) ^ (-γ)) m := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast m.pos
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  let fm : ℝ → ℝ := fun x ↦ ((m : ℝ) + x)⁻¹ * x ^ (-γ)
  have hanti : AntitoneOn fm (Set.Ici (1 : ℝ)) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := by linarith [Set.mem_Ici.mp hx]
    have hy0 : 0 < y := by linarith [Set.mem_Ici.mp hy]
    dsimp only [fm]
    exact mul_le_mul (inv_anti₀ (by linarith) (by linarith))
      (Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith)) (by positivity) (by positivity)
  have hfm_nonneg : ∀ x ∈ Set.Ioi (1 : ℝ), 0 ≤ fm x := fun x hx ↦ by
    have : 0 < x := by linarith [Set.mem_Ioi.mp hx]
    dsimp only [fm]
    positivity
  have hfm_sum : Summable fun n : ℕ+ ↦ fm (n : ℝ) := by
    have hpow_sum : Summable fun n : ℕ+ ↦ (n : ℝ) ^ (-1 - γ) :=
      summable_pnat_rpow_iff.mpr (by linarith)
    refine hpow_sum.of_nonneg_of_le (fun n ↦ by dsimp only [fm]; positivity) fun n ↦ ?_
    have hn0 : (0 : ℝ) < (n : ℝ) := pnat_coe_pos n
    dsimp only [fm]
    calc ((m : ℝ) + (n : ℝ))⁻¹ * (n : ℝ) ^ (-γ)
        ≤ (n : ℝ)⁻¹ * (n : ℝ) ^ (-γ) := by gcongr; linarith
      _ = (n : ℝ) ^ (-1 - γ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hn0, show (-1 : ℝ) + -γ = -1 - γ by ring]
  have hfm_int : IntegrableOn fm (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_add_inv_mul_rpow hm0 hγ
  have hge_int : ∫ x in Set.Ioi (1 : ℝ), fm x ≤ ∑' n : ℕ+, fm (n : ℝ) :=
    tsum_pnat_ge_integral_Ioi hanti hfm_nonneg hfm_sum
  have hsub : ∫ x in Set.Ioi (m : ℝ), fm x ≤ ∫ x in Set.Ioi (1 : ℝ), fm x :=
    setIntegral_mono_set hfm_int
      (ae_restrict_of_forall_mem measurableSet_Ioi hfm_nonneg)
      (Set.Ioi_subset_Ioi hm1).eventuallySubset
  have hchange : ∫ x in Set.Ioi (m : ℝ), fm x =
      (m : ℝ) ^ (-γ) * ∫ t in Set.Ioi (1 : ℝ), (1 + t)⁻¹ * t ^ (-γ) := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi fm (1 : ℝ) hm0
    rw [mul_one, smul_eq_mul] at hcomp
    have hmul : ∫ x in Set.Ioi (m : ℝ), fm x =
        (m : ℝ) * ∫ t in Set.Ioi (1 : ℝ), fm ((m : ℝ) * t) := by
      rw [hcomp, mul_inv_cancel_left₀ hm0.ne']
    rw [hmul, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    dsimp only [fm]
    rw [show (m : ℝ) + (m : ℝ) * t = (m : ℝ) * (1 + t) by ring, mul_inv,
      Real.mul_rpow hm0.le ht0.le]
    field_simp [hm0.ne']
  have hhilb : hilbertOp (fun n : ℕ+ ↦ c₀ * (n : ℝ) ^ (-γ)) m = c₀ * ∑' n : ℕ+, fm (n : ℝ) := by
    rw [hilbertOp_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [fm]
    ring
  rw [hhilb, mul_assoc, mul_comm (∫ t in Set.Ioi (1 : ℝ), (1 + t)⁻¹ * t ^ (-γ))]
  exact mul_le_mul_of_nonneg_left (hchange.symm.trans_le (hsub.trans hge_int)) hc₀.le

/-! ### Unboundedness of the Classical Hilbert Operator for $\alpha < \beta$ -/

/-- For `p > 0` and `-1 < α < β`, there exists a sequence `a ∈ l_α^p` whose image under the
classical Hilbert operator `hilbertOp a` does not belong to `l_β^p`. -/
theorem exists_memWeightedLp_not_memWeightedLp_hilbertOp {p α β : ℝ}
    (hp : 0 < p) (hα : -1 < α) (hαβ : α < β) :
    ∃ a : ℕ+ → ℝ, MemWeightedLp p α a ∧ ¬ MemWeightedLp p β (hilbertOp a) := by
  set ε : ℝ := (β - α) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hαβ)
  set γ : ℝ := (1 + α + ε) / p
  have hγ : 0 < γ := div_pos (by linarith) hp
  set c₀ : ℝ := (ε / (1 + ε)) ^ (1 / p)
  have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos (div_pos hε (by linarith)) _
  let a : ℕ+ → ℝ := fun n ↦ c₀ * (n : ℝ) ^ (-γ)
  have ha_mem : MemWeightedLp p α a := by
    rw [memWeightedLp_def]
    have hsum : Summable (fun n : ℕ+ ↦ (ε / (1 + ε)) * (n : ℝ) ^ (-1 - ε)) :=
      (summable_pnat_rpow_iff.mpr (by linarith)).mul_left _
    refine hsum.congr fun n ↦ ?_
    have hn0 : (0 : ℝ) < (n : ℝ) := pnat_coe_pos n
    have ha_nonneg : 0 ≤ a n := mul_nonneg hc₀.le (pnat_rpow_pos n _).le
    rw [abs_of_nonneg ha_nonneg]
    dsimp only [a]
    rw [Real.mul_rpow hc₀.le (pnat_rpow_pos n _).le,
      show c₀ ^ p = ε / (1 + ε) by
        dsimp only [c₀]
        rw [← Real.rpow_mul (div_pos hε (by linarith)).le, one_div_mul_cancel hp.ne',
          Real.rpow_one],
      ← Real.rpow_mul hn0.le,
      show -γ * p = -(1 + α + ε) by dsimp only [γ]; field_simp [hp.ne'],
      mul_left_comm, ← Real.rpow_add hn0]
    congr 2
    ring
  refine ⟨a, ha_mem, fun hmem ↦ ?_⟩
  set I : ℝ := ∫ t in Set.Ioi (1 : ℝ), (1 + t)⁻¹ * t ^ (-γ)
  have hint_pow : IntegrableOn (fun t : ℝ ↦ t ^ (-1 - γ)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hint_I : IntegrableOn (fun t : ℝ ↦ (1 + t)⁻¹ * t ^ (-γ)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_add_inv_mul_rpow zero_lt_one hγ
  have hI_pos : 0 < I := by
    have hlow : (1 / 2 : ℝ) * ∫ t in Set.Ioi (1 : ℝ), t ^ (-1 - γ) ≤ I := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hint_pow.const_mul (1 / 2)) hint_I measurableSet_Ioi fun t ht ↦ ?_
      have ht1 : (1 : ℝ) < t := ht
      have ht0 : 0 < t := by linarith
      calc (1 / 2 : ℝ) * t ^ (-1 - γ)
          = (1 / 2 : ℝ) * (t⁻¹ * t ^ (-γ)) := by
            rw [← Real.rpow_neg_one t, ← Real.rpow_add ht0, sub_eq_add_neg]
        _ = (2 * t)⁻¹ * t ^ (-γ) := by rw [mul_inv, one_div, mul_assoc]
        _ ≤ (1 + t)⁻¹ * t ^ (-γ) := by gcongr; linarith
    have hval : ∫ t in Set.Ioi (1 : ℝ), t ^ (-1 - γ) = γ⁻¹ := by
      rw [integral_Ioi_rpow_neg_one_sub zero_lt_one hγ, Real.one_rpow, mul_one]
    rw [hval] at hlow
    have : 0 < (1 / 2 : ℝ) * γ⁻¹ := by positivity
    linarith
  rw [memWeightedLp_def] at hmem
  have hlow_sum : Summable (fun m : ℕ+ ↦ (c₀ * I) ^ p * (m : ℝ) ^ (β - α - 1 - ε)) := by
    refine hmem.of_nonneg_of_le (fun m ↦ by positivity) fun m ↦ ?_
    have hm0 : (0 : ℝ) < (m : ℝ) := pnat_coe_pos m
    have hnonneg : 0 ≤ c₀ * I * (m : ℝ) ^ (-γ) := by positivity
    have hle_abs : c₀ * I * (m : ℝ) ^ (-γ) ≤ |hilbertOp a m| :=
      (hilbertOp_power_lower_bound hγ hc₀ m).trans (le_abs_self _)
    calc (c₀ * I) ^ p * (m : ℝ) ^ (β - α - 1 - ε)
        = (m : ℝ) ^ β * (c₀ * I * (m : ℝ) ^ (-γ)) ^ p := by
          rw [Real.mul_rpow (by positivity) (pnat_rpow_pos m _).le, ← Real.rpow_mul hm0.le,
            show -γ * p = -(1 + α + ε) by dsimp only [γ]; field_simp [hp.ne'],
            mul_left_comm, ← Real.rpow_add hm0]
          congr 2; ring
      _ ≤ (m : ℝ) ^ β * |hilbertOp a m| ^ p :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnonneg hle_abs hp.le)
            (pnat_rpow_pos m β).le
  have hdiv : Summable (fun m : ℕ+ ↦ (m : ℝ) ^ (β - α - 1 - ε)) := by
    have hcp : (c₀ * I) ^ p ≠ 0 := (Real.rpow_pos_of_pos (mul_pos hc₀ hI_pos) p).ne'
    simpa [inv_mul_cancel_left₀ hcp] using hlow_sum.mul_left (((c₀ * I) ^ p)⁻¹)
  have hlt : β - α - 1 - ε < -1 := summable_pnat_rpow_iff.mp hdiv
  dsimp only [ε] at hlt
  linarith

/-- The classical Hilbert operator `H = H_{unitIcoVolume}` is not bounded from `l_α^p` into `l_β^p`
whenever `p > 0` and `-1 < α < β`. -/
theorem not_isBoundedGenHilbertOp_unitIcoVolume_of_lt {p α β : ℝ}
    (hp : 0 < p) (hα : -1 < α) (hαβ : α < β) :
    ¬ IsBoundedGenHilbertOp unitIcoVolume p α β := by
  intro hbdd
  obtain ⟨a, ha_mem, ha_not⟩ := exists_memWeightedLp_not_memWeightedLp_hilbertOp hp hα hαβ
  have hmem := ((isBoundedGenHilbertOp_def unitIcoVolume p α β).mp hbdd).1 a ha_mem
  rw [genHilbertOp_unitIcoVolume] at hmem
  exact ha_not hmem.2

/-! ### Moment Decay Predicate and Equivalence with `Asymptotics.IsBigO` -/

/-- A Borel measure `μ` on `[0, 1)` has `s`-power moment decay if there exists `C > 0` such that
`μ[n] ≤ C * n ^ (-s)` for all `n : ℕ+`. -/
def HasMomentDecay (s : ℝ) (μ : Measure (Set.Ico (0 : ℝ) 1)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ+, borelMoment μ n ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-s))

/-- Definitional unfolding of `HasMomentDecay`. -/
theorem hasMomentDecay_def (s : ℝ) (μ : Measure (Set.Ico (0 : ℝ) 1)) :
    HasMomentDecay s μ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ+, borelMoment μ n ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-s)) :=
  Iff.rfl

/-- Every measure satisfying `HasMomentDecay s μ` is a finite measure. -/
theorem HasMomentDecay.isFiniteMeasure {s : ℝ} {μ : Measure (Set.Ico (0 : ℝ) 1)}
    (h : HasMomentDecay s μ) : IsFiniteMeasure μ := by
  rcases (hasMomentDecay_def s μ).mp h with ⟨C, _, hC⟩
  have h1 := hC 1
  rw [borelMoment_one] at h1
  exact ⟨h1.trans_lt ENNReal.ofReal_lt_top⟩

/-- Every moment of a measure satisfying `HasMomentDecay s μ` is finite. -/
theorem HasMomentDecay.borelMoment_lt_top {s : ℝ} {μ : Measure (Set.Ico (0 : ℝ) 1)}
    (h : HasMomentDecay s μ) (n : ℕ+) : borelMoment μ n < ⊤ := by
  rcases (hasMomentDecay_def s μ).mp h with ⟨_, _, hC⟩
  exact (hC n).trans_lt ENNReal.ofReal_lt_top

/-- `HasMomentDecay s μ` is equivalent to finiteness of all moments together with the asymptotic
bound `μ[n] = O(n ^ (-s))` as `n → ∞`. -/
theorem hasMomentDecay_iff_isBigO (s : ℝ) (μ : Measure (Set.Ico (0 : ℝ) 1)) :
    HasMomentDecay s μ ↔
      (∀ n : ℕ+, borelMoment μ n < ⊤) ∧
        (fun n : ℕ+ ↦ (borelMoment μ n).toReal) =O[Filter.atTop]
          (fun n : ℕ+ ↦ (n : ℝ) ^ (-s)) := by
  constructor
  · intro h
    refine ⟨h.borelMoment_lt_top, ?_⟩
    rcases (hasMomentDecay_def s μ).mp h with ⟨C, hC, hbound⟩
    refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun n ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      Real.norm_eq_abs, abs_of_nonneg (pnat_rpow_pos n (-s)).le]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound n)
    rwa [ENNReal.toReal_ofReal (mul_nonneg hC.le (pnat_rpow_pos n (-s)).le)] at hle
  · rintro ⟨hfin, hO⟩
    obtain ⟨C₀, hEv⟩ := Asymptotics.isBigO_iff.mp hO
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hEv
    let S : Finset ℕ := Finset.Icc 1 (N : ℕ)
    have hS_ne : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, N.pos⟩⟩
    let g : ℕ → ℝ := fun k ↦
      if hk : 0 < k then (borelMoment μ ⟨k, hk⟩).toReal / (k : ℝ) ^ (-s) else 0
    set C : ℝ := max (max C₀ (S.sup' hS_ne g)) 1
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine (hasMomentDecay_def s μ).mpr ⟨C, hC, fun n ↦ ?_⟩
    have hreal : (borelMoment μ n).toReal ≤ C * (n : ℝ) ^ (-s) := by
      by_cases hle : N ≤ n
      · have h1 := hN n hle
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
          Real.norm_eq_abs, abs_of_nonneg (pnat_rpow_pos n (-s)).le] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_left _ _)) (pnat_rpow_pos n (-s)).le)
      · have hlt : (n : ℕ) ≤ (N : ℕ) := le_of_lt (not_le.mp hle)
        have hmem : (n : ℕ) ∈ S := Finset.mem_Icc.mpr ⟨n.pos, hlt⟩
        have hgn : g (n : ℕ) = (borelMoment μ n).toReal / (n : ℝ) ^ (-s) := by
          dsimp only [g]
          rw [dite_eq_left n.pos]
          rfl
        have hle_C : (borelMoment μ n).toReal / (n : ℝ) ^ (-s) ≤ C := by
          rw [← hgn]
          exact (Finset.le_sup' g hmem).trans ((le_max_right _ _).trans (le_max_left _ _))
        exact (div_le_iff₀ (pnat_rpow_pos n (-s))).mp hle_C
    rw [← ENNReal.ofReal_toReal (hfin n).ne]
    exact ENNReal.ofReal_le_ofReal hreal

/-! ### Layer-Cake Moment Identity and Equivalence of `(2)` and `(3)` -/

/-- Layer-cake representation of higher moments: for every Borel measure `μ` on `[0, 1)` and
`n : ℕ+` with `2 ≤ (n : ℕ)`,
`μ[n] = (n - 1) * ∫⁻ t in (0, 1), t ^ (n - 2) * μ {x | t ≤ x}`. -/
theorem borelMoment_eq_lintegral_tail (μ : Measure (Set.Ico (0 : ℝ) 1)) {n : ℕ+}
    (hn : 2 ≤ (n : ℕ)) :
    borelMoment μ n =
      ENNReal.ofReal ((n : ℝ) - 1) *
        ∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (t ^ ((n : ℕ) - 2)) * μ {x : Set.Ico (0 : ℝ) 1 | t ≤ (x : ℝ)} := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsub : (n : ℕ) - 2 + 1 = (n : ℕ) - 1 := by omega
  have hden : (((n : ℕ) - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_ofNat]
    ring
  let g : ℝ → ℝ := fun t ↦ ((n : ℝ) - 1) * t ^ ((n : ℕ) - 2)
  have hg_int : ∀ t > 0, IntervalIntegrable g volume 0 t := fun t _ ↦
    (continuous_const.mul (continuous_pow _)).intervalIntegrable 0 t
  have hg_nn : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
    exact mul_nonneg hn1_pos.le (pow_nonneg ht0 _)
  have hlayer := MeasureTheory.lintegral_comp_eq_lintegral_meas_le_mul μ
    (f := (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ))
    (ae_of_all _ fun x ↦ x.2.1)
    continuous_subtype_val.measurable.aemeasurable
    hg_int hg_nn
  have hlhs : ∫⁻ x, ENNReal.ofReal (∫ t in (0 : ℝ)..(x : ℝ), g t) ∂μ = borelMoment μ n := by
    rw [borelMoment_def]
    refine lintegral_congr fun x ↦ ?_
    congr 1
    dsimp only [g]
    rw [intervalIntegral.integral_const_mul, integral_pow, hden, hsub,
      zero_pow (by omega : (n : ℕ) - 1 ≠ 0), sub_zero,
      mul_div_cancel₀ _ hn1_pos.ne']
  rw [hlhs] at hlayer
  rw [hlayer]
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 ∪ Set.Ici (1 : ℝ) := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    constructor
    · intro ht
      by_cases h1 : t < 1
      · exact Or.inl ⟨ht, h1⟩
      · exact Or.inr (not_lt.mp h1)
    · rintro (⟨ht, _⟩ | h1)
      · exact ht
      · linarith
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ici (1 : ℝ)) :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_le.mpr ht1.2 ht2
  rw [hunion, lintegral_union measurableSet_Ici hdisj]
  have hzero : ∫⁻ t in Set.Ici (1 : ℝ),
      μ {a : Set.Ico (0 : ℝ) 1 | t ≤ (a : ℝ)} * ENNReal.ofReal (g t) = 0 := by
    refine setLIntegral_eq_zero measurableSet_Ici fun t ht ↦ ?_
    have hempty : {a : Set.Ico (0 : ℝ) 1 | t ≤ (a : ℝ)} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact a.2.2.trans_le ht
    rw [hempty, measure_empty, zero_mul]
    rfl
  rw [hzero, add_zero, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  dsimp only [g]
  rw [ENNReal.ofReal_mul hn1_pos.le]
  ring

/-- `(2) ⇒ (3)`: every `s`-Carleson measure (`s > 0`) on `[0, 1)` satisfies `HasMomentDecay s μ`. -/
theorem IsSCarlesonMeasure.hasMomentDecay {s : ℝ} (hs : 0 < s)
    {μ : Measure (Set.Ico (0 : ℝ) 1)} (hμ : IsSCarlesonMeasure s μ) :
    HasMomentDecay s μ := by
  rcases (isSCarlesonMeasure_def s μ).mp hμ with ⟨C₁, hC₁, hCar⟩
  obtain ⟨C₂, hC₂, hBeta⟩ := exists_mul_beta_nat_le hs
  set C : ℝ := max C₁ (C₁ * C₂)
  have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine (hasMomentDecay_def s μ).mpr ⟨C, hC, fun n ↦ ?_⟩
  by_cases hn1 : (n : ℕ) = 1
  · have hn_eq : n = 1 := PNat.eq hn1
    subst hn_eq
    have h0 := hCar ⟨0, Set.left_mem_Ico.mpr zero_lt_one⟩
    have huniv : {x : Set.Ico (0 : ℝ) 1 | (0 : ℝ) ≤ (x : ℝ)} = Set.univ := by
      ext x; simp [x.2.1]
    rw [borelMoment_one, ← huniv]
    refine h0.trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [PNat.val_ofNat, Nat.cast_one, Real.one_rpow, mul_one, sub_zero]
    exact le_max_left _ _
  · have hn2 : 2 ≤ (n : ℕ) := by have := n.pos; omega
    have hn_sub_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    rw [borelMoment_eq_lintegral_tail μ hn2]
    have hmono : ∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (t ^ ((n : ℕ) - 2)) * μ {x : Set.Ico (0 : ℝ) 1 | t ≤ (x : ℝ)} ≤
        ∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (C₁ * (t ^ (((n : ℝ) - 1) - 1) * (1 - t) ^ ((1 + s) - 1))) := by
      refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun t ht ↦ ?_)
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      have htail := hCar ⟨t, ht0.le, ht1⟩
      have hpow : t ^ ((n : ℕ) - 2) = t ^ (((n : ℝ) - 1) - 1) := by
        rw [← Real.rpow_natCast, Nat.cast_sub hn2, Nat.cast_ofNat]
        congr 1; ring
      have h1s : (1 - t) ^ s = (1 - t) ^ ((1 + s) - 1) := by congr 1; ring
      calc ENNReal.ofReal (t ^ ((n : ℕ) - 2)) * μ {x : Set.Ico (0 : ℝ) 1 | t ≤ (x : ℝ)}
          ≤ ENNReal.ofReal (t ^ ((n : ℕ) - 2)) * ENNReal.ofReal (C₁ * (1 - t) ^ s) :=
            mul_le_mul_right htail _
        _ = ENNReal.ofReal (C₁ * (t ^ (((n : ℝ) - 1) - 1) * (1 - t) ^ ((1 + s) - 1))) := by
            rw [← ENNReal.ofReal_mul (pow_nonneg ht0.le _), hpow, h1s]
            congr 1; ring
    have hint_beta : IntegrableOn
        (fun t : ℝ ↦ t ^ (((n : ℝ) - 1) - 1) * (1 - t) ^ ((1 + s) - 1)) (Set.Ioo (0 : ℝ) 1) :=
      (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hn_sub_pos, by linarith⟩)
    have hofReal : ∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (C₁ * (t ^ (((n : ℝ) - 1) - 1) * (1 - t) ^ ((1 + s) - 1))) =
        ENNReal.ofReal (C₁ * ProbabilityTheory.beta ((n : ℝ) - 1) (1 + s)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_beta.const_mul C₁)]
      · rw [integral_const_mul, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le zero_le_one,
          TauCeti.integral_rpow_mul_one_sub_rpow hn_sub_pos (by linarith)]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact mul_nonneg hC₁.le (mul_nonneg (Real.rpow_nonneg ht.1.le _)
          (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _))
    calc ENNReal.ofReal ((n : ℝ) - 1) *
          ∫⁻ t in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (t ^ ((n : ℕ) - 2)) * μ {x : Set.Ico (0 : ℝ) 1 | t ≤ (x : ℝ)}
        ≤ ENNReal.ofReal ((n : ℝ) - 1) *
            ENNReal.ofReal (C₁ * ProbabilityTheory.beta ((n : ℝ) - 1) (1 + s)) := by
          rw [← hofReal]
          exact mul_le_mul_right hmono _
      _ = ENNReal.ofReal (C₁ * (((n : ℝ) - 1) * ProbabilityTheory.beta ((n : ℝ) - 1) (1 + s))) := by
          rw [← ENNReal.ofReal_mul hn_sub_pos.le]
          congr 1; ring
      _ ≤ ENNReal.ofReal (C₁ * (C₂ * (n : ℝ) ^ (-s))) := by
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hBeta (n : ℕ) hn2) hC₁.le)
      _ ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-s)) := by
          rw [← mul_assoc]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (pnat_rpow_pos n (-s)).le)

/-- `(3) ⇒ (2)` directly for any `s > 0`: power moment decay implies the `s`-Carleson condition. -/
theorem HasMomentDecay.isSCarlesonMeasure {s : ℝ} (hs : 0 < s)
    {μ : Measure (Set.Ico (0 : ℝ) 1)} (hμ : HasMomentDecay s μ) :
    IsSCarlesonMeasure s μ := by
  rcases (hasMomentDecay_def s μ).mp hμ with ⟨C, hC, hbound⟩
  set C' : ℝ := max (C / (1 / 2 : ℝ) ^ s) (Real.exp 1 * C * (2 : ℝ) ^ s)
  have hC' : 0 < C' :=
    lt_of_lt_of_le (div_pos hC (Real.rpow_pos_of_pos (by norm_num) s)) (le_max_left _ _)
  refine (isSCarlesonMeasure_def s μ).mpr ⟨C', hC', fun t ↦ ?_⟩
  by_cases ht : (t : ℝ) < 1 / 2
  · have h1t : (1 / 2 : ℝ) ≤ 1 - (t : ℝ) := by linarith
    have hpow : (1 / 2 : ℝ) ^ s ≤ (1 - (t : ℝ)) ^ s :=
      Real.rpow_le_rpow (by norm_num) h1t hs.le
    calc μ {x : Set.Ico (0 : ℝ) 1 | (t : ℝ) ≤ (x : ℝ)}
        ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = borelMoment μ 1 := (borelMoment_one μ).symm
      _ ≤ ENNReal.ofReal (C * (1 : ℝ) ^ (-s)) := by simpa using hbound 1
      _ = ENNReal.ofReal C := by rw [Real.one_rpow, mul_one]
      _ ≤ ENNReal.ofReal (C' * (1 - (t : ℝ)) ^ s) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : C = (C / (1 / 2 : ℝ) ^ s) * (1 / 2 : ℝ) ^ s := by
            rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by norm_num) s).ne']
          rw [h1]
          exact mul_le_mul (le_max_left _ _) hpow (by positivity) hC'.le
  · push Not at ht
    have h1t_pos : 0 < 1 - (t : ℝ) := sub_pos.mpr t.2.2
    set k : ℕ := Nat.floor (1 / (1 - (t : ℝ)))
    have hinv_ge : (2 : ℝ) ≤ 1 / (1 - (t : ℝ)) := by
      rw [le_div_iff₀ h1t_pos]
      linarith
    have hk2 : 2 ≤ k := Nat.le_floor hinv_ge
    have hk_le : (k : ℝ) ≤ 1 / (1 - (t : ℝ)) := Nat.floor_le (by positivity)
    have hlt_k1 : 1 / (1 - (t : ℝ)) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_ge : 1 / (2 * (1 - (t : ℝ))) ≤ (k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have : 1 / (1 - (t : ℝ)) ≤ 2 * (k : ℝ) := by linarith
      rw [div_le_iff₀ (by positivity)]
      have := (div_le_iff₀ h1t_pos).mp this
      linarith
    let n : ℕ+ := ⟨k, by omega⟩
    have hn_coe : (n : ℝ) = (k : ℝ) := rfl
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    have ht_ge : 1 - 1 / (k : ℝ) ≤ (t : ℝ) := by
      have h1 : 1 - (t : ℝ) ≤ 1 / (k : ℝ) := by
        rw [le_div_iff₀ hk_pos]
        have := (le_div_iff₀ h1t_pos).mp hk_le
        linarith
      linarith
    have hexp_le : (Real.exp 1)⁻¹ ≤ (t : ℝ) ^ (k - 1) := by
      have hbase_pos : 0 < 1 - 1 / (k : ℝ) := by
        rw [sub_pos, div_lt_one hk_pos]
        exact_mod_cast (by omega : 1 < k)
      have hinv_eq : (1 - 1 / (k : ℝ))⁻¹ = 1 + 1 / ((k : ℝ) - 1) := by
        field_simp [hk_pos.ne', hkm1_pos.ne']
        ring
      have hstep : (1 - 1 / (k : ℝ))⁻¹ ≤ Real.exp (1 / ((k : ℝ) - 1)) := by
        rw [hinv_eq, add_comm]
        exact Real.add_one_le_exp _
      have hpow_le : ((1 - 1 / (k : ℝ))⁻¹) ^ (k - 1) ≤ Real.exp 1 := by
        calc ((1 - 1 / (k : ℝ))⁻¹) ^ (k - 1)
            ≤ (Real.exp (1 / ((k : ℝ) - 1))) ^ (k - 1) :=
              pow_le_pow_left₀ (by positivity) hstep (k - 1)
          _ = Real.exp (((k - 1 : ℕ) : ℝ) * (1 / ((k : ℝ) - 1))) := by
              rw [← Real.exp_nat_mul]
          _ = Real.exp 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, mul_one_div_cancel hkm1_pos.ne']
      have h1 : (Real.exp 1)⁻¹ ≤ (1 - 1 / (k : ℝ)) ^ (k - 1) := by
        rw [inv_pow] at hpow_le
        rw [inv_le_comm₀ (Real.exp_pos 1) (pow_pos hbase_pos _)]
        exact hpow_le
      exact h1.trans (pow_le_pow_left₀ hbase_pos.le ht_ge (k - 1))
    have hmom_low : ENNReal.ofReal ((Real.exp 1)⁻¹) *
        μ {x : Set.Ico (0 : ℝ) 1 | (t : ℝ) ≤ (x : ℝ)} ≤ borelMoment μ n := by
      rw [borelMoment_def]
      calc ENNReal.ofReal ((Real.exp 1)⁻¹) * μ {x : Set.Ico (0 : ℝ) 1 | (t : ℝ) ≤ (x : ℝ)}
          = ∫⁻ _ in {x : Set.Ico (0 : ℝ) 1 | (t : ℝ) ≤ (x : ℝ)},
              ENNReal.ofReal ((Real.exp 1)⁻¹) ∂μ := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in {x : Set.Ico (0 : ℝ) 1 | (t : ℝ) ≤ (x : ℝ)},
              ENNReal.ofReal ((x : ℝ) ^ ((n : ℕ) - 1)) ∂μ := by
            refine setLIntegral_mono' (measurableSet_le measurable_const measurable_subtype_coe)
              fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
            exact hexp_le.trans (pow_le_pow_left₀ t.2.1 hx (k - 1))
        _ ≤ ∫⁻ x, ENNReal.ofReal ((x : ℝ) ^ ((n : ℕ) - 1)) ∂μ := setLIntegral_le_lintegral _ _
    have hmul := hmom_low.trans (hbound n)
    have hinv_rpow : (k : ℝ) ^ (-s) ≤ (2 : ℝ) ^ s * (1 - (t : ℝ)) ^ s := by
      rw [Real.rpow_neg hk_pos.le, ← Real.inv_rpow hk_pos.le,
        ← Real.mul_rpow (by norm_num) h1t_pos.le]
      refine Real.rpow_le_rpow (by positivity) ?_ hs.le
      rw [inv_le_iff_one_le_mul₀ hk_pos]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (1 - (t : ℝ)))).mp hk_ge
      linarith
    have heq : μ {x : Set.Ico (0 : ℝ) 1 | (t : ℝ) ≤ (x : ℝ)} =
        ENNReal.ofReal (Real.exp 1) *
          (ENNReal.ofReal ((Real.exp 1)⁻¹) * μ {x : Set.Ico (0 : ℝ) 1 | (t : ℝ) ≤ (x : ℝ)}) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos 1).le,
        mul_inv_cancel₀ (Real.exp_pos 1).ne', ENNReal.ofReal_one, one_mul]
    rw [heq]
    calc ENNReal.ofReal (Real.exp 1) *
          (ENNReal.ofReal ((Real.exp 1)⁻¹) * μ {x : Set.Ico (0 : ℝ) 1 | (t : ℝ) ≤ (x : ℝ)})
        ≤ ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (C * (n : ℝ) ^ (-s)) :=
          mul_le_mul_right hmul _
      _ = ENNReal.ofReal (Real.exp 1 * C * (k : ℝ) ^ (-s)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos 1).le, hn_coe, mul_assoc]
      _ ≤ ENNReal.ofReal (Real.exp 1 * C * ((2 : ℝ) ^ s * (1 - (t : ℝ)) ^ s)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hinv_rpow (by positivity))
      _ ≤ ENNReal.ofReal (C' * (1 - (t : ℝ)) ^ s) := by
          rw [← mul_assoc]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg h1t_pos.le s))

/-- For any `s > 0`, a Borel measure `μ` on `[0, 1)` is an `s`-Carleson measure iff its moments
satisfy `HasMomentDecay s μ`. -/
theorem isSCarlesonMeasure_iff_hasMomentDecay {s : ℝ} (hs : 0 < s)
    (μ : Measure (Set.Ico (0 : ℝ) 1)) :
    IsSCarlesonMeasure s μ ↔ HasMomentDecay s μ :=
  ⟨fun h ↦ h.hasMomentDecay hs, fun h ↦ h.isSCarlesonMeasure hs⟩

/-! ### Quantitative Schur/Hölder Estimate and `(3) ⇒ (1)` -/

private lemma schur_holder_row_bound {p α β : ℝ}
    (hp : 1 < p) (hα0 : -1 < α) (hα1 : α < p - 1) (hβ0 : -1 < β)
    (a : ℕ+ → ℝ) (m : ℕ+) :
    ENNReal.ofReal ((m : ℝ) ^ β) *
      (∑' n : ℕ+, ENNReal.ofReal ((1 / ((m : ℝ) + (n : ℝ)) ^ (1 + (β - α) / p)) * |a n|)) ^ p ≤
      ENNReal.ofReal (ProbabilityTheory.beta ((1 + β) / p) (1 - (1 + α) / p) ^ (p - 1)) *
        ∑' n : ℕ+, ENNReal.ofReal ((1 / ((m : ℝ) + (n : ℝ)) ^ (1 + (β - α) / p)) *
          ((n : ℝ) ^ ((1 + α) * (1 - 1 / p)) / (m : ℝ) ^ (1 - (1 + β) / p)) * |a n| ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 hp1
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    exact ⟨hp, by dsimp only [q]; field_simp [hp0.ne', hp1.ne']; ring⟩
  set s : ℝ := 1 + (β - α) / p
  set B : ℝ := ProbabilityTheory.beta ((1 + β) / p) (1 - (1 + α) / p)
  have hB : 0 < B := beta_pos (div_pos (by linarith) hp0)
    (sub_pos.mpr ((div_lt_one hp0).mpr (by linarith)))
  let K : ℕ+ → ℝ := fun n ↦ 1 / ((m : ℝ) + (n : ℝ)) ^ s
  let w₁ : ℕ+ → ℝ := fun n ↦ (n : ℝ) ^ ((1 + α) * (1 - 1 / p)) / (m : ℝ) ^ (1 - (1 + β) / p)
  let w₂ : ℕ+ → ℝ := fun n ↦ (m : ℝ) ^ ((1 / (p - 1)) * (1 - (1 + β) / p)) / (n : ℝ) ^ ((1 + α) / p)
  have hK_pos : ∀ n : ℕ+, 0 < K n := fun n ↦ by dsimp only [K]; positivity
  have hw₁_pos : ∀ n : ℕ+, 0 < w₁ n := fun n ↦ div_pos (pnat_rpow_pos n _) (pnat_rpow_pos m _)
  have hw₂_pos : ∀ n : ℕ+, 0 < w₂ n := fun n ↦ div_pos (pnat_rpow_pos m _) (pnat_rpow_pos n _)
  let f : ℕ+ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((K n * w₁ n) ^ (1 / p) * |a n|)
  let g : ℕ+ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((K n * w₂ n) ^ (1 / q))
  have hfg : ∀ n : ℕ+, f n * g n = ENNReal.ofReal (K n * |a n|) := by
    intro n
    dsimp only [f, g]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hprod : (K n * w₁ n) ^ (1 / p) * (K n * w₂ n) ^ (1 / q) = K n := by
      rw [Real.mul_rpow (hK_pos n).le (hw₁_pos n).le,
        Real.mul_rpow (hK_pos n).le (hw₂_pos n).le]
      have hK_comb : K n ^ (1 / p) * K n ^ (1 / q) = K n := by
        rw [← Real.rpow_add (hK_pos n), one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
      have hw_comb : w₁ n ^ (1 / p) * w₂ n ^ (1 / q) = 1 := by
        have hm0 : (0 : ℝ) < (m : ℝ) := pnat_coe_pos m
        have hn0 : (0 : ℝ) < (n : ℝ) := pnat_coe_pos n
        dsimp only [w₁, w₂]
        rw [Real.div_rpow (pnat_rpow_pos n _).le (pnat_rpow_pos m _).le,
          Real.div_rpow (pnat_rpow_pos m _).le (pnat_rpow_pos n _).le,
          ← Real.rpow_mul hn0.le, ← Real.rpow_mul hm0.le,
          ← Real.rpow_mul hm0.le, ← Real.rpow_mul hn0.le]
        have he1 : (1 + α) * (1 - 1 / p) * (1 / p) = (1 + α) / p * (1 / q) := by
          dsimp only [q]; field_simp [hp0.ne', hp1.ne']
        have he2 : (1 - (1 + β) / p) * (1 / p) = 1 / (p - 1) * (1 - (1 + β) / p) * (1 / q) := by
          dsimp only [q]; field_simp [hp0.ne', hp1.ne']
        rw [he1, he2]
        have hn_ne : (n : ℝ) ^ ((1 + α) / p * (1 / q)) ≠ 0 := (pnat_rpow_pos n _).ne'
        have hm_ne : (m : ℝ) ^ (1 / (p - 1) * (1 - (1 + β) / p) * (1 / q)) ≠ 0 :=
          (pnat_rpow_pos m _).ne'
        field_simp [hn_ne, hm_ne]
      calc K n ^ (1 / p) * w₁ n ^ (1 / p) * (K n ^ (1 / q) * w₂ n ^ (1 / q))
          = (K n ^ (1 / p) * K n ^ (1 / q)) * (w₁ n ^ (1 / p) * w₂ n ^ (1 / q)) := by ring
        _ = K n * 1 := by rw [hK_comb, hw_comb]
        _ = K n := mul_one _
    calc (K n * w₁ n) ^ (1 / p) * |a n| * (K n * w₂ n) ^ (1 / q)
        = ((K n * w₁ n) ^ (1 / p) * (K n * w₂ n) ^ (1 / q)) * |a n| := by ring
      _ = K n * |a n| := by rw [hprod]
  have hfp : ∀ n : ℕ+, f n ^ p = ENNReal.ofReal (K n * w₁ n * |a n| ^ p) := fun n ↦ by
    dsimp only [f]
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
      Real.mul_rpow (by positivity) (abs_nonneg _),
      ← Real.rpow_mul (mul_nonneg (hK_pos n).le (hw₁_pos n).le),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hgq : ∀ n : ℕ+, g n ^ q = ENNReal.ofReal (K n * w₂ n) := fun n ↦ by
    dsimp only [g]
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
      ← Real.rpow_mul (mul_nonneg (hK_pos n).le (hw₂_pos n).le),
      one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count hpq
    (measurable_of_countable f).aemeasurable (measurable_of_countable g).aemeasurable
  simp only [lintegral_count, Pi.mul_apply, hfg, hfp, hgq] at hH
  have hH_p : (∑' n : ℕ+, ENNReal.ofReal (K n * |a n|)) ^ p ≤
      (∑' n : ℕ+, ENNReal.ofReal (K n * w₁ n * |a n| ^ p)) *
        (∑' n : ℕ+, ENNReal.ofReal (K n * w₂ n)) ^ (p - 1) := by
    have h1 := ENNReal.rpow_le_rpow hH hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ← ENNReal.rpow_mul, show (1 / q) * p = p - 1 by dsimp only [q]; field_simp [hp0.ne', hp1.ne']]
      at h1
    exact h1
  have hW2 : ∑' n : ℕ+, ENNReal.ofReal (K n * w₂ n) ≤
      ENNReal.ofReal (B * (m : ℝ) ^ ((1 - p / (p - 1)) * β)) := by
    have hsum2 := summable_weightCoeff2_term hp hα0 hα1 hβ0 m
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (hK_pos n).le (hw₂_pos n).le) hsum2]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle2 := weightCoeff2_le hp hα0 hα1 hβ0 m
    rwa [weightCoeff2_def] at hle2
  have hW2_p : (∑' n : ℕ+, ENNReal.ofReal (K n * w₂ n)) ^ (p - 1) ≤
      ENNReal.ofReal (B ^ (p - 1) * (m : ℝ) ^ (-β)) := by
    calc (∑' n : ℕ+, ENNReal.ofReal (K n * w₂ n)) ^ (p - 1)
        ≤ (ENNReal.ofReal (B * (m : ℝ) ^ ((1 - p / (p - 1)) * β))) ^ (p - 1) :=
          ENNReal.rpow_le_rpow hW2 hp1.le
      _ = ENNReal.ofReal ((B * (m : ℝ) ^ ((1 - p / (p - 1)) * β)) ^ (p - 1)) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hp1.le
      _ = ENNReal.ofReal (B ^ (p - 1) * (m : ℝ) ^ (-β)) := by
          congr 1
          rw [Real.mul_rpow hB.le (pnat_rpow_pos m _).le, ← Real.rpow_mul (pnat_coe_pos m).le]
          congr 2
          field_simp [hp1.ne']
          ring
  calc ENNReal.ofReal ((m : ℝ) ^ β) * (∑' n : ℕ+, ENNReal.ofReal (K n * |a n|)) ^ p
      ≤ ENNReal.ofReal ((m : ℝ) ^ β) *
          ((∑' n : ℕ+, ENNReal.ofReal (K n * w₁ n * |a n| ^ p)) *
            ENNReal.ofReal (B ^ (p - 1) * (m : ℝ) ^ (-β))) :=
        mul_le_mul_right (hH_p.trans (mul_le_mul_right hW2_p _)) _
    _ = (ENNReal.ofReal ((m : ℝ) ^ β) * ENNReal.ofReal (B ^ (p - 1) * (m : ℝ) ^ (-β))) *
          ∑' n : ℕ+, ENNReal.ofReal (K n * w₁ n * |a n| ^ p) := by ring
    _ = ENNReal.ofReal (B ^ (p - 1)) *
          ∑' n : ℕ+, ENNReal.ofReal (K n * w₁ n * |a n| ^ p) := by
        congr 1
        rw [← ENNReal.ofReal_mul (pnat_rpow_pos m β).le]
        congr 1
        rw [mul_left_comm, ← Real.rpow_add (pnat_coe_pos m), add_neg_cancel, Real.rpow_zero,
          mul_one]

/-- Quantitative Schur/Hölder norm bound for generalized Hilbert series operators: if
`1 < p`, `-1 < α, β < p - 1`, `C ≥ 0`, and `μ[n] ≤ C * n ^ (-(1 + (β - α) / p))` for all `n : ℕ+`,
then for every `a ∈ l_α^p`, the defining series of `H_μ a` converges absolutely, `H_μ a ∈ l_β^p`,
and `‖H_μ a‖_{p, β} ≤ C * B((1 + β) / p, 1 - (1 + α) / p) * ‖a‖_{p, α}`. -/
theorem weightedLpNorm_genHilbertOp_le_of_moment_le {p α β C : ℝ}
    (hp : 1 < p) (hα0 : -1 < α) (hα1 : α < p - 1) (hβ0 : -1 < β) (hβ1 : β < p - 1)
    (hC : 0 ≤ C) {μ : Measure (Set.Ico (0 : ℝ) 1)}
    (hμ : ∀ n : ℕ+, borelMoment μ n ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(1 + (β - α) / p))))
    {a : ℕ+ → ℝ} (ha : MemWeightedLp p α a) :
    (∀ m : ℕ+, (∑' n : ℕ+, borelMoment μ (m + n) * ENNReal.ofReal |a n|) < ⊤) ∧
      MemWeightedLp p β (genHilbertOp μ a) ∧
      weightedLpNorm p β (genHilbertOp μ a) ≤
        C * ProbabilityTheory.beta ((1 + β) / p) (1 - (1 + α) / p) * weightedLpNorm p α a := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set s : ℝ := 1 + (β - α) / p
  set B : ℝ := ProbabilityTheory.beta ((1 + β) / p) (1 - (1 + α) / p)
  have hB : 0 < B := beta_pos (div_pos (by linarith) hp0)
    (sub_pos.mpr ((div_lt_one hp0).mpr (by linarith)))
  let K : ℕ+ → ℕ+ → ℝ := fun m n ↦ 1 / ((m : ℝ) + (n : ℝ)) ^ s
  let w₁ : ℕ+ → ℕ+ → ℝ := fun m n ↦
    (n : ℝ) ^ ((1 + α) * (1 - 1 / p)) / (m : ℝ) ^ (1 - (1 + β) / p)
  have hK_pos : ∀ m n : ℕ+, 0 < K m n := fun m n ↦ by dsimp only [K]; positivity
  have hw₁_pos : ∀ m n : ℕ+, 0 < w₁ m n := fun m n ↦ div_pos (pnat_rpow_pos n _) (pnat_rpow_pos m _)
  have htonelli :
      ∑' m : ℕ+, ENNReal.ofReal ((m : ℝ) ^ β) *
        (∑' n : ℕ+, ENNReal.ofReal (K m n * |a n|)) ^ p ≤
        ENNReal.ofReal (B ^ p * weightedLpNorm p α a ^ p) := by
    calc ∑' m : ℕ+, ENNReal.ofReal ((m : ℝ) ^ β) *
          (∑' n : ℕ+, ENNReal.ofReal (K m n * |a n|)) ^ p
        ≤ ∑' m : ℕ+, ENNReal.ofReal (B ^ (p - 1)) *
            ∑' n : ℕ+, ENNReal.ofReal (K m n * w₁ m n * |a n| ^ p) :=
          tsum_le_tsum (fun m ↦ schur_holder_row_bound hp hα0 hα1 hβ0 a m)
      _ = ENNReal.ofReal (B ^ (p - 1)) *
            ∑' m : ℕ+, ∑' n : ℕ+, ENNReal.ofReal (K m n * w₁ m n * |a n| ^ p) :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (B ^ (p - 1)) *
            ∑' n : ℕ+, ∑' m : ℕ+, ENNReal.ofReal (K m n * w₁ m n * |a n| ^ p) := by
          rw [tsum_comm]
      _ ≤ ENNReal.ofReal (B ^ (p - 1)) *
            ∑' n : ℕ+, ENNReal.ofReal B * ENNReal.ofReal ((n : ℝ) ^ α * |a n| ^ p) := by
          refine mul_le_mul_right (tsum_le_tsum fun n ↦ ?_) _
          have hpull : (∑' m : ℕ+, ENNReal.ofReal (K m n * w₁ m n * |a n| ^ p)) =
              (∑' m : ℕ+, ENNReal.ofReal (K m n * w₁ m n)) * ENNReal.ofReal (|a n| ^ p) := by
            rw [← ENNReal.tsum_mul_right]
            refine tsum_congr fun m ↦ ?_
            rw [ENNReal.ofReal_mul (mul_nonneg (hK_pos m n).le (hw₁_pos m n).le)]
          rw [hpull]
          have hW1 : (∑' m : ℕ+, ENNReal.ofReal (K m n * w₁ m n)) ≤
              ENNReal.ofReal (B * (n : ℝ) ^ α) := by
            have hsum1 := summable_weightCoeff1_term hp hα1 hβ0 hβ1 n
            rw [← ENNReal.ofReal_tsum_of_nonneg
              (fun m ↦ mul_nonneg (hK_pos m n).le (hw₁_pos m n).le) hsum1]
            refine ENNReal.ofReal_le_ofReal ?_
            have hle1 := weightCoeff1_le hp hα1 hβ0 hβ1 n
            rwa [weightCoeff1_def] at hle1
          calc (∑' m : ℕ+, ENNReal.ofReal (K m n * w₁ m n)) * ENNReal.ofReal (|a n| ^ p)
              ≤ ENNReal.ofReal (B * (n : ℝ) ^ α) * ENNReal.ofReal (|a n| ^ p) :=
                mul_le_mul_left hW1 _
            _ = ENNReal.ofReal B * ENNReal.ofReal ((n : ℝ) ^ α * |a n| ^ p) := by
                rw [ENNReal.ofReal_mul hB.le, mul_assoc,
                  ← ENNReal.ofReal_mul (pnat_rpow_pos n α).le]
      _ = ENNReal.ofReal (B ^ p) * ∑' n : ℕ+, ENNReal.ofReal ((n : ℝ) ^ α * |a n| ^ p) := by
          rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            show B ^ (p - 1) * B = B ^ p by
              conv_rhs => rw [show p = (p - 1) + 1 by ring]
              rw [Real.rpow_add hB, Real.rpow_one]]
      _ = ENNReal.ofReal (B ^ p * weightedLpNorm p α a ^ p) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
              ((memWeightedLp_def p α a).mp ha),
            ← weightedLpNorm_rpow_eq_tsum hp0 α a, ← ENNReal.ofReal_mul (by positivity)]
  let S : ℕ+ → ℝ≥0∞ := fun m ↦ ∑' n : ℕ+, borelMoment μ (m + n) * ENNReal.ofReal |a n|
  have hS_le : ∀ m : ℕ+, S m ≤ ENNReal.ofReal C * ∑' n : ℕ+, ENNReal.ofReal (K m n * |a n|) := by
    intro m
    dsimp only [S]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n ↦ ?_
    have hmn := hμ (m + n)
    have hmn_eq : (((m + n : ℕ+) : ℝ) ^ (-s)) = K m n := by
      dsimp only [K]
      rw [PNat.add_coe, Nat.cast_add, Real.rpow_neg (by positivity), one_div]
    rw [hmn_eq] at hmn
    calc borelMoment μ (m + n) * ENNReal.ofReal |a n|
        ≤ ENNReal.ofReal (C * K m n) * ENNReal.ofReal |a n| := mul_le_mul_left hmn _
      _ = ENNReal.ofReal C * ENNReal.ofReal (K m n * |a n|) := by
          rw [ENNReal.ofReal_mul hC, mul_assoc, ← ENNReal.ofReal_mul (hK_pos m n).le]
  have hmaster : ∑' m : ℕ+, ENNReal.ofReal ((m : ℝ) ^ β) * (S m) ^ p ≤
      ENNReal.ofReal ((C * B * weightedLpNorm p α a) ^ p) := by
    calc ∑' m : ℕ+, ENNReal.ofReal ((m : ℝ) ^ β) * (S m) ^ p
        ≤ ∑' m : ℕ+, ENNReal.ofReal ((m : ℝ) ^ β) *
            (ENNReal.ofReal C * ∑' n : ℕ+, ENNReal.ofReal (K m n * |a n|)) ^ p :=
          tsum_le_tsum fun m ↦ mul_le_mul_right (ENNReal.rpow_le_rpow (hS_le m) hp0.le) _
      _ = ENNReal.ofReal (C ^ p) *
            ∑' m : ℕ+, ENNReal.ofReal ((m : ℝ) ^ β) *
              (∑' n : ℕ+, ENNReal.ofReal (K m n * |a n|)) ^ p := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun m ↦ ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_rpow_of_nonneg hC hp0.le]
          ring
      _ ≤ ENNReal.ofReal (C ^ p) * ENNReal.ofReal (B ^ p * weightedLpNorm p α a ^ p) :=
          mul_le_mul_right htonelli _
      _ = ENNReal.ofReal ((C * B * weightedLpNorm p α a) ^ p) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow (mul_nonneg hC hB.le) (weightedLpNorm_nonneg p α a),
            Real.mul_rpow hC hB.le, mul_assoc]
  have hS_lt_top : ∀ m : ℕ+, S m < ⊤ := by
    intro m
    have hterm : ENNReal.ofReal ((m : ℝ) ^ β) * (S m) ^ p < ⊤ :=
      (le_tsum (fun k : ℕ+ ↦ ENNReal.ofReal ((k : ℝ) ^ β) * (S k) ^ p) m).trans_lt
        (hmaster.trans_lt ENNReal.ofReal_lt_top)
    have hpow_lt : (S m) ^ p < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top] at hterm
      · exact lt_irrefl ⊤ hterm
      · exact (ENNReal.ofReal_pos.mpr (pnat_rpow_pos m β)).ne'
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos hp0] at hpow_lt
    exact lt_irrefl ⊤ hpow_lt
  have habs_le : ∀ m : ℕ+, ENNReal.ofReal |genHilbertOp μ a m| ≤ S m := by
    intro m
    have hsum_abs : Summable fun n : ℕ+ ↦ (borelMoment μ (m + n)).toReal * |a n| := by
      rw [summable_iff_tsum_ofReal_lt_top (fun n ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))]
      have heq : (∑' n : ℕ+, ENNReal.ofReal ((borelMoment μ (m + n)).toReal * |a n|)) = S m := by
        dsimp only [S]
        refine tsum_congr fun n ↦ ?_
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal ((hμ (m + n)).trans_lt ENNReal.ofReal_lt_top).ne]
      rw [heq]
      exact hS_lt_top m
    have hle_real : |genHilbertOp μ a m| ≤ ∑' n : ℕ+, (borelMoment μ (m + n)).toReal * |a n| := by
      rw [genHilbertOp_def]
      have hnorm := norm_tsum_le_tsum_norm (f := fun n : ℕ+ ↦ (borelMoment μ (m + n)).toReal * a n)
      have hsum_norm : Summable fun n : ℕ+ ↦ ‖(borelMoment μ (m + n)).toReal * a n‖ := by
        refine hsum_abs.congr fun n ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      have h1 := hnorm hsum_norm
      rw [Real.norm_eq_abs] at h1
      refine h1.trans_eq (tsum_congr fun n ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    calc ENNReal.ofReal |genHilbertOp μ a m|
        ≤ ENNReal.ofReal (∑' n : ℕ+, (borelMoment μ (m + n)).toReal * |a n|) :=
          ENNReal.ofReal_le_ofReal hle_real
      _ = ∑' n : ℕ+, ENNReal.ofReal ((borelMoment μ (m + n)).toReal * |a n|) :=
          ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_abs
      _ = S m := by
          dsimp only [S]
          refine tsum_congr fun n ↦ ?_
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal ((hμ (m + n)).trans_lt ENNReal.ofReal_lt_top).ne]
  have houtput_enn : ∑' m : ℕ+, ENNReal.ofReal ((m : ℝ) ^ β * |genHilbertOp μ a m| ^ p) ≤
      ENNReal.ofReal ((C * B * weightedLpNorm p α a) ^ p) := by
    refine (tsum_le_tsum fun m ↦ ?_).trans hmaster
    rw [ENNReal.ofReal_mul (pnat_rpow_pos m β).le,
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    exact mul_le_mul_right (ENNReal.rpow_le_rpow (habs_le m) hp0.le) _
  have hmem_out : MemWeightedLp p β (genHilbertOp μ a) := by
    rw [memWeightedLp_def, summable_iff_tsum_ofReal_lt_top (fun m ↦ by positivity)]
    exact houtput_enn.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hS_lt_top, hmem_out, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity)
      ((memWeightedLp_def p β (genHilbertOp μ a)).mp hmem_out),
    ← weightedLpNorm_rpow_eq_tsum hp0 β (genHilbertOp μ a)] at houtput_enn
  have hpow_le : weightedLpNorm p β (genHilbertOp μ a) ^ p ≤
      (C * B * weightedLpNorm p α a) ^ p :=
    (ENNReal.ofReal_le_ofReal_iff
      (Real.rpow_nonneg (mul_nonneg (mul_nonneg hC hB.le) (weightedLpNorm_nonneg p α a)) p)).mp
      houtput_enn
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg (weightedLpNorm_nonneg p β _) p)
    hpow_le (one_div_nonneg.mpr hp0.le)
  rw [← Real.rpow_mul (weightedLpNorm_nonneg p β _), mul_one_div_cancel hp0.ne', Real.rpow_one,
    ← Real.rpow_mul (mul_nonneg (mul_nonneg hC hB.le) (weightedLpNorm_nonneg p α a)),
    mul_one_div_cancel hp0.ne', Real.rpow_one] at hr
  exact hr

/-- `(3) ⇒ (1)`: moment decay `HasMomentDecay (1 + (β - α) / p) μ` implies boundedness of
`H_μ : l_α^p → l_β^p` whenever `1 < p` and `-1 < α, β < p - 1`. -/
theorem HasMomentDecay.isBoundedGenHilbertOp {p α β : ℝ}
    (hp : 1 < p) (hα0 : -1 < α) (hα1 : α < p - 1) (hβ0 : -1 < β) (hβ1 : β < p - 1)
    {μ : Measure (Set.Ico (0 : ℝ) 1)} (hμ : HasMomentDecay (1 + (β - α) / p) μ) :
    IsBoundedGenHilbertOp μ p α β := by
  rcases (hasMomentDecay_def _ μ).mp hμ with ⟨C, hC, hbound⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hB : 0 ≤ ProbabilityTheory.beta ((1 + β) / p) (1 - (1 + α) / p) :=
    (beta_pos (div_pos (by linarith) hp0)
      (sub_pos.mpr ((div_lt_one hp0).mpr (by linarith)))).le
  refine (isBoundedGenHilbertOp_def μ p α β).mpr ⟨fun a ha ↦ ?_,
    C * ProbabilityTheory.beta ((1 + β) / p) (1 - (1 + α) / p), mul_nonneg hC.le hB, fun a ha ↦ ?_⟩
  · have h := weightedLpNorm_genHilbertOp_le_of_moment_le hp hα0 hα1 hβ0 hβ1 hC.le hbound ha
    exact ⟨h.1, h.2.1⟩
  · exact (weightedLpNorm_genHilbertOp_le_of_moment_le hp hα0 hα1 hβ0 hβ1 hC.le hbound ha).2.2

/-! ### Necessity of the Carleson Condition `(1) ⇒ (2)` and Sharpness at `0` -/

private lemma carleson_test_seq_bound {p α β C : ℝ}
    (hp : 0 < p) (hC0 : 0 ≤ C) {μ : Measure (Set.Ico (0 : ℝ) 1)}
    (h : IsBoundedGenHilbertOp μ p α β)
    (hnorm : ∀ a : ℕ+ → ℝ, MemWeightedLp p α a →
      weightedLpNorm p β (genHilbertOp μ a) ≤ C * weightedLpNorm p α a)
    {b : ℝ} (hb_pos : 0 < b) (hb1 : b < 1) :
    μ {x : Set.Ico (0 : ℝ) 1 | b ≤ (x : ℝ)} < ⊤ ∧
      (1 - b ^ 2) * (μ {x : Set.Ico (0 : ℝ) 1 | b ≤ (x : ℝ)}).toReal ^ p *
        (∑' n : ℕ+, (n : ℝ) ^ (-α / p) * (b ^ (1 + 2 / p)) ^ (n : ℕ)) ^ p *
        (∑' m : ℕ+, (m : ℝ) ^ β * (b ^ p) ^ (m : ℕ)) ≤ C ^ p := by
  have hr2 : 0 < 1 + 2 / p := by positivity
  have h1b2 : 0 < 1 - b ^ 2 := by nlinarith
  have hb2_lt : b ^ 2 < 1 := by nlinarith
  let a : ℕ+ → ℝ := fun n ↦
    (1 - b ^ 2) ^ (1 / p) * (n : ℝ) ^ (-α / p) * (b ^ (2 / p)) ^ (n : ℕ)
  have ha_nonneg : ∀ n : ℕ+, 0 ≤ a n := fun n ↦ by dsimp only [a]; positivity
  have hgeom_sum : HasSum (fun n : ℕ+ ↦ (b ^ 2) ^ (n : ℕ)) (b ^ 2 / (1 - b ^ 2)) := by
    have h0 : HasSum (fun k : ℕ ↦ (b ^ 2) ^ k) (1 - b ^ 2)⁻¹ :=
      hasSum_geometric_of_lt_one (by positivity) hb2_lt
    have h1 := h0.mul_left (b ^ 2)
    rw [← div_eq_mul_inv] at h1
    refine pnatEquivNat.symm.hasSum_iff.mp ?_
    refine h1.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, pnatEquivNat_symm_coe, pow_succ']
  have ha_term : ∀ n : ℕ+, (n : ℝ) ^ α * |a n| ^ p = (1 - b ^ 2) * (b ^ 2) ^ (n : ℕ) := by
    intro n
    have hn0 : (0 : ℝ) < (n : ℝ) := pnat_coe_pos n
    rw [abs_of_nonneg (ha_nonneg n)]
    dsimp only [a]
    have hb_pow : ((b ^ (2 / p)) ^ (n : ℕ)) ^ p = (b ^ 2) ^ (n : ℕ) := by
      rw [← Real.rpow_natCast (b ^ (2 / p)), ← Real.rpow_mul hb_pos.le,
        ← Real.rpow_mul hb_pos.le,
        show (2 / p) * ((n : ℕ) : ℝ) * p = (2 : ℝ) * ((n : ℕ) : ℝ) by field_simp [hp.ne'],
        Real.rpow_mul hb_pos.le, Real.rpow_two, Real.rpow_natCast]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (pnat_rpow_pos n _).le,
      ← Real.rpow_mul h1b2.le, one_div_mul_cancel hp.ne', Real.rpow_one,
      ← Real.rpow_mul hn0.le, div_mul_cancel₀ _ hp.ne', hb_pow]
    have hcancel : (n : ℝ) ^ α * (n : ℝ) ^ (-α) = 1 := by
      rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
    calc (n : ℝ) ^ α * ((1 - b ^ 2) * (n : ℝ) ^ (-α) * (b ^ 2) ^ (n : ℕ))
        = ((n : ℝ) ^ α * (n : ℝ) ^ (-α)) * ((1 - b ^ 2) * (b ^ 2) ^ (n : ℕ)) := by ring
      _ = (1 - b ^ 2) * (b ^ 2) ^ (n : ℕ) := by rw [hcancel, one_mul]
  have ha_mem : MemWeightedLp p α a := by
    rw [memWeightedLp_def]
    refine (hgeom_sum.summable.mul_left (1 - b ^ 2)).congr fun n ↦ (ha_term n).symm
  have ha_norm_le : weightedLpNorm p α a ≤ 1 := by
    have hpow : weightedLpNorm p α a ^ p ≤ 1 := by
      rw [weightedLpNorm_rpow_eq_tsum hp α a]
      have htsum : (∑' n : ℕ+, (n : ℝ) ^ α * |a n| ^ p) = b ^ 2 := by
        have hmul := hgeom_sum.mul_left (1 - b ^ 2)
        rw [mul_div_cancel₀ _ h1b2.ne'] at hmul
        simpa only [ha_term] using hmul.tsum_eq
      rw [htsum]
      exact hb2_lt.le
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (weightedLpNorm_nonneg p α a) p)
      hpow (one_div_nonneg.mpr hp.le)
    rw [← Real.rpow_mul (weightedLpNorm_nonneg p α a), mul_one_div_cancel hp.ne',
      Real.rpow_one, Real.one_rpow] at hr
    exact hr
  have htail_lt_top : μ {x : Set.Ico (0 : ℝ) 1 | b ≤ (x : ℝ)} < ⊤ := by
    have hmom := h.borelMoment_lt_top hp 1 1
    have hle : ENNReal.ofReal b * μ {x : Set.Ico (0 : ℝ) 1 | b ≤ (x : ℝ)} ≤
        borelMoment μ (1 + 1) := by
      rw [borelMoment_def]
      calc ENNReal.ofReal b * μ {x : Set.Ico (0 : ℝ) 1 | b ≤ (x : ℝ)}
          = ∫⁻ _ in {x : Set.Ico (0 : ℝ) 1 | b ≤ (x : ℝ)}, ENNReal.ofReal b ∂μ :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in {x : Set.Ico (0 : ℝ) 1 | b ≤ (x : ℝ)},
              ENNReal.ofReal ((x : ℝ) ^ (((1 + 1 : ℕ+) : ℕ) - 1)) ∂μ := by
            refine setLIntegral_mono' (measurableSet_le measurable_const measurable_subtype_coe)
              fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
            simpa using hx
        _ ≤ ∫⁻ x, ENNReal.ofReal ((x : ℝ) ^ (((1 + 1 : ℕ+) : ℕ) - 1)) ∂μ :=
            setLIntegral_le_lintegral _ _
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hb_pos).ne'] at hle
    exact hmom.not_ge hle
  refine ⟨htail_lt_top, ?_⟩
  set M_b : ℝ := (μ {x : Set.Ico (0 : ℝ) 1 | b ≤ (x : ℝ)}).toReal
  have hMb_nonneg : 0 ≤ M_b := ENNReal.toReal_nonneg
  have hmom_ge : ∀ m n : ℕ+, b ^ (m : ℕ) * b ^ (n : ℕ) * M_b ≤ (borelMoment μ (m + n)).toReal := by
    intro m n
    have hle : ENNReal.ofReal (b ^ (m : ℕ) * b ^ (n : ℕ)) *
        μ {x : Set.Ico (0 : ℝ) 1 | b ≤ (x : ℝ)} ≤ borelMoment μ (m + n) := by
      rw [borelMoment_def]
      calc ENNReal.ofReal (b ^ (m : ℕ) * b ^ (n : ℕ)) *
            μ {x : Set.Ico (0 : ℝ) 1 | b ≤ (x : ℝ)}
          = ∫⁻ _ in {x : Set.Ico (0 : ℝ) 1 | b ≤ (x : ℝ)},
              ENNReal.ofReal (b ^ (m : ℕ) * b ^ (n : ℕ)) ∂μ :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in {x : Set.Ico (0 : ℝ) 1 | b ≤ (x : ℝ)},
              ENNReal.ofReal ((x : ℝ) ^ (((m + n : ℕ+) : ℕ) - 1)) ∂μ := by
            refine setLIntegral_mono' (measurableSet_le measurable_const measurable_subtype_coe)
              fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
            rw [← pow_add, ← PNat.add_coe]
            calc b ^ ((m + n : ℕ+) : ℕ)
                ≤ b ^ (((m + n : ℕ+) : ℕ) - 1) :=
                  pow_le_pow_of_le_one hb_pos.le hb1.le (Nat.sub_le _ _)
              _ ≤ (x : ℝ) ^ (((m + n : ℕ+) : ℕ) - 1) :=
                  pow_le_pow_left₀ hb_pos.le hx _
        _ ≤ ∫⁻ x, ENNReal.ofReal ((x : ℝ) ^ (((m + n : ℕ+) : ℕ) - 1)) ∂μ :=
            setLIntegral_le_lintegral _ _
    have hfin := h.borelMoment_lt_top hp m n
    have hto := ENNReal.toReal_mono hfin.ne hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hto
  have hbp_lt : b ^ p < 1 := Real.rpow_lt_one hb_pos.le hb1 hp
  have hbr_lt : b ^ (1 + 2 / p) < 1 := Real.rpow_lt_one hb_pos.le hb1 hr2
  set S_n : ℝ := ∑' n : ℕ+, (n : ℝ) ^ (-α / p) * (b ^ (1 + 2 / p)) ^ (n : ℕ)
  set S_m : ℝ := ∑' m : ℕ+, (m : ℝ) ^ β * (b ^ p) ^ (m : ℕ)
  have hSn_sum : Summable fun n : ℕ+ ↦ (n : ℝ) ^ (-α / p) * (b ^ (1 + 2 / p)) ^ (n : ℕ) := by
    have h1 := summable_pnat_rpow_mul_pow (c := 1 - α / p) (x := b ^ (1 + 2 / p))
      (by positivity) hbr_lt
    simpa only [show (1 - α / p) - 1 = -α / p by ring] using h1
  have hSm_sum : Summable fun m : ℕ+ ↦ (m : ℝ) ^ β * (b ^ p) ^ (m : ℕ) := by
    have h1 := summable_pnat_rpow_mul_pow (c := 1 + β) (x := b ^ p) (by positivity) hbp_lt
    simpa only [show (1 + β) - 1 = β by ring] using h1
  have hSn_nonneg : 0 ≤ S_n := tsum_nonneg fun n ↦ by positivity
  have hH_low : ∀ m : ℕ+,
      (1 - b ^ 2) ^ (1 / p) * M_b * b ^ (m : ℕ) * S_n ≤ genHilbertOp μ a m := by
    intro m
    rw [genHilbertOp_def]
    dsimp only [S_n]
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      (hSn_sum.mul_left _) (h.summable hp ha_mem m)
    have hb_comb : b ^ (n : ℕ) * (b ^ (2 / p)) ^ (n : ℕ) = (b ^ (1 + 2 / p)) ^ (n : ℕ) := by
      rw [← mul_pow, Real.rpow_add hb_pos, Real.rpow_one]
    have hstep : (1 - b ^ 2) ^ (1 / p) * M_b * b ^ (m : ℕ) *
        ((n : ℝ) ^ (-α / p) * (b ^ (1 + 2 / p)) ^ (n : ℕ)) =
        (b ^ (m : ℕ) * b ^ (n : ℕ) * M_b) * a n := by
      dsimp only [a]
      rw [← hb_comb]
      ring
    rw [hstep]
    exact mul_le_mul_of_nonneg_right (hmom_ge m n) (ha_nonneg n)
  have hout_mem := (((isBoundedGenHilbertOp_def μ p α β).mp h).1 a ha_mem).2
  have hnorm_bound : weightedLpNorm p β (genHilbertOp μ a) ^ p ≤ C ^ p := by
    have h1 := (hnorm a ha_mem).trans (mul_le_of_le_one_right hC0 ha_norm_le)
    exact Real.rpow_le_rpow (weightedLpNorm_nonneg p β _) h1 hp.le
  rw [weightedLpNorm_rpow_eq_tsum hp β (genHilbertOp μ a)] at hnorm_bound
  refine le_trans ?_ hnorm_bound
  dsimp only [S_m]
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun m ↦ ?_) (hSm_sum.mul_left _)
    ((memWeightedLp_def p β (genHilbertOp μ a)).mp hout_mem)
  have hbm_pow : (b ^ (m : ℕ)) ^ p = (b ^ p) ^ (m : ℕ) := by
    rw [← Real.rpow_natCast b (m : ℕ), ← Real.rpow_mul hb_pos.le,
      mul_comm ((m : ℕ) : ℝ) p, Real.rpow_mul hb_pos.le, Real.rpow_natCast]
  have hterm_eq : (1 - b ^ 2) * M_b ^ p * S_n ^ p * ((m : ℝ) ^ β * (b ^ p) ^ (m : ℕ)) =
      (m : ℝ) ^ β * ((1 - b ^ 2) ^ (1 / p) * M_b * b ^ (m : ℕ) * S_n) ^ p := by
    rw [Real.mul_rpow (by positivity) hSn_nonneg,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hMb_nonneg,
      ← Real.rpow_mul h1b2.le, one_div_mul_cancel hp.ne', Real.rpow_one, hbm_pow]
    ring
  rw [hterm_eq]
  have hle_abs : (1 - b ^ 2) ^ (1 / p) * M_b * b ^ (m : ℕ) * S_n ≤ |genHilbertOp μ a m| :=
    (hH_low m).trans (le_abs_self _)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hle_abs hp.le) (pnat_rpow_pos m β).le

private lemma tail_bound_ge_half_of_isBoundedGenHilbertOp {p α β C d₁ d₂ : ℝ}
    (hp : 0 < p) (hα : α < p) (hβ : -1 < β) (hC0 : 0 ≤ C) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {μ : Measure (Set.Ico (0 : ℝ) 1)} (h : IsBoundedGenHilbertOp μ p α β)
    (hnorm : ∀ a : ℕ+ → ℝ, MemWeightedLp p α a →
      weightedLpNorm p β (genHilbertOp μ a) ≤ C * weightedLpNorm p α a)
    (hZhu₁ : ∀ {x : ℝ}, (1 / 2 : ℝ) ^ p ≤ x → x < 1 →
      d₁ * (1 - x) ^ (-(1 + β)) ≤ ∑' n : ℕ+, (n : ℝ) ^ ((1 + β) - 1) * x ^ (n : ℕ))
    (hZhu₂ : ∀ {x : ℝ}, (1 / 2 : ℝ) ^ (1 + 2 / p) ≤ x → x < 1 →
      d₂ * (1 - x) ^ (-(1 - α / p)) ≤ ∑' n : ℕ+, (n : ℝ) ^ ((1 - α / p) - 1) * x ^ (n : ℕ))
    {b : ℝ} (hb0 : 1 / 2 ≤ b) (hb1 : b < 1) :
    let K₁ : ℝ := p * max 1 ((1 / 2 : ℝ) ^ (p - 1))
    let K₂ : ℝ := (1 + 2 / p) * max 1 ((1 / 2 : ℝ) ^ ((1 + 2 / p) - 1))
    let D : ℝ := d₁ * K₁ ^ (-(1 + β)) * (d₂ * K₂ ^ (-(1 - α / p))) ^ p
    μ {x : Set.Ico (0 : ℝ) 1 | b ≤ (x : ℝ)} ≤
      ENNReal.ofReal ((C / D ^ (1 / p) + 1) * (1 - b) ^ (1 + (β - α) / p)) := by
  intro K₁ K₂ D
  have hr2 : 0 < 1 + 2 / p := by positivity
  have hK₁ : 0 < K₁ := mul_pos hp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hK₂ : 0 < K₂ := mul_pos hr2 (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hD : 0 < D := by positivity
  set s : ℝ := 1 + (β - α) / p
  have hb_pos : 0 < b := by linarith
  have h1b : 0 < 1 - b := sub_pos.mpr hb1
  have h1b2 : 0 < 1 - b ^ 2 := by nlinarith
  have hbp_lt : b ^ p < 1 := Real.rpow_lt_one hb_pos.le hb1 hp
  have hbr_lt : b ^ (1 + 2 / p) < 1 := Real.rpow_lt_one hb_pos.le hb1 hr2
  obtain ⟨htail_lt_top, hmain_low⟩ := carleson_test_seq_bound hp hC0 h hnorm hb_pos hb1
  set M_b : ℝ := (μ {x : Set.Ico (0 : ℝ) 1 | b ≤ (x : ℝ)}).toReal
  have hMb_nonneg : 0 ≤ M_b := ENNReal.toReal_nonneg
  set S_n : ℝ := ∑' n : ℕ+, (n : ℝ) ^ (-α / p) * (b ^ (1 + 2 / p)) ^ (n : ℕ)
  set S_m : ℝ := ∑' m : ℕ+, (m : ℝ) ^ β * (b ^ p) ^ (m : ℕ)
  have hSn_nonneg : 0 ≤ S_n := tsum_nonneg fun n ↦ by positivity
  have hSm_low : d₁ * K₁ ^ (-(1 + β)) * (1 - b) ^ (-(1 + β)) ≤ S_m := by
    have hbp_ge : (1 / 2 : ℝ) ^ p ≤ b ^ p := Real.rpow_le_rpow (by norm_num) hb0 hp.le
    have hz := hZhu₁ hbp_ge hbp_lt
    rw [show (1 + β) - 1 = β by ring] at hz
    have hcomp := one_sub_rpow_le_mul_one_sub hp hb0 hb1
    have h1bp : 0 < 1 - b ^ p := sub_pos.mpr hbp_lt
    have hrp : (K₁ * (1 - b)) ^ (-(1 + β)) ≤ (1 - b ^ p) ^ (-(1 + β)) :=
      Real.rpow_le_rpow_of_nonpos h1bp hcomp (by linarith)
    rw [Real.mul_rpow hK₁.le h1b.le] at hrp
    calc d₁ * K₁ ^ (-(1 + β)) * (1 - b) ^ (-(1 + β))
        = d₁ * (K₁ ^ (-(1 + β)) * (1 - b) ^ (-(1 + β))) := by ring
      _ ≤ d₁ * (1 - b ^ p) ^ (-(1 + β)) := mul_le_mul_of_nonneg_left hrp hd₁.le
      _ ≤ S_m := hz
  have hSn_low : d₂ * K₂ ^ (-(1 - α / p)) * (1 - b) ^ (-(1 - α / p)) ≤ S_n := by
    have hbr_ge : (1 / 2 : ℝ) ^ (1 + 2 / p) ≤ b ^ (1 + 2 / p) :=
      Real.rpow_le_rpow (by norm_num) hb0 hr2.le
    have hz := hZhu₂ hbr_ge hbr_lt
    rw [show (1 - α / p) - 1 = -α / p by ring] at hz
    have hcomp := one_sub_rpow_le_mul_one_sub hr2 hb0 hb1
    have h1br : 0 < 1 - b ^ (1 + 2 / p) := sub_pos.mpr hbr_lt
    have hrp : (K₂ * (1 - b)) ^ (-(1 - α / p)) ≤ (1 - b ^ (1 + 2 / p)) ^ (-(1 - α / p)) :=
      Real.rpow_le_rpow_of_nonpos h1br hcomp (by linarith [div_lt_one hp |>.mpr hα])
    rw [Real.mul_rpow hK₂.le h1b.le] at hrp
    calc d₂ * K₂ ^ (-(1 - α / p)) * (1 - b) ^ (-(1 - α / p))
        = d₂ * (K₂ ^ (-(1 - α / p)) * (1 - b) ^ (-(1 - α / p))) := by ring
      _ ≤ d₂ * (1 - b ^ (1 + 2 / p)) ^ (-(1 - α / p)) := mul_le_mul_of_nonneg_left hrp hd₂.le
      _ ≤ S_n := hz
  have h1b2_ge : 1 - b ≤ 1 - b ^ 2 := by nlinarith
  have hprod_low : M_b ^ p * D * (1 - b) ^ (-(p * s)) ≤ C ^ p := by
    have hSn_p : (d₂ * K₂ ^ (-(1 - α / p))) ^ p * (1 - b) ^ (-(1 - α / p) * p) ≤ S_n ^ p := by
      have h1 := Real.rpow_le_rpow (by positivity) hSn_low hp.le
      rwa [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul h1b.le] at h1
    have hexp : (1 - b) * (1 - b) ^ (-(1 - α / p) * p) * (1 - b) ^ (-(1 + β)) =
        (1 - b) ^ (-(p * s)) := by
      calc (1 - b) * (1 - b) ^ (-(1 - α / p) * p) * (1 - b) ^ (-(1 + β))
          = (1 - b) ^ (1 : ℝ) * (1 - b) ^ (-(1 - α / p) * p) * (1 - b) ^ (-(1 + β)) := by
            rw [Real.rpow_one]
        _ = (1 - b) ^ (1 + (-(1 - α / p) * p) + (-(1 + β))) := by
            rw [← Real.rpow_add h1b, ← Real.rpow_add h1b]
        _ = (1 - b) ^ (-(p * s)) := by
            congr 1
            dsimp only [s]
            field_simp [hp.ne']
            ring
    calc M_b ^ p * D * (1 - b) ^ (-(p * s))
        = (1 - b) * M_b ^ p *
            ((d₂ * K₂ ^ (-(1 - α / p))) ^ p * (1 - b) ^ (-(1 - α / p) * p)) *
            (d₁ * K₁ ^ (-(1 + β)) * (1 - b) ^ (-(1 + β))) := by
          rw [← hexp]; dsimp only [D]; ring
      _ ≤ (1 - b ^ 2) * M_b ^ p * S_n ^ p * S_m := by gcongr
      _ ≤ C ^ p := hmain_low
  have hMb_p : M_b ^ p ≤ (C ^ p / D) * (1 - b) ^ (p * s) := by
    have h1 : M_b ^ p * D ≤ C ^ p * (1 - b) ^ (p * s) := by
      have hmul := mul_le_mul_of_nonneg_right hprod_low (Real.rpow_nonneg h1b.le (p * s))
      rw [mul_assoc, ← Real.rpow_add h1b, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
      exact hmul
    rw [div_mul_eq_mul_div, le_div_iff₀ hD]
    exact h1
  have hMb_le : M_b ≤ (C / D ^ (1 / p)) * (1 - b) ^ s := by
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hMb_nonneg p) hMb_p (one_div_nonneg.mpr hp.le)
    rw [← Real.rpow_mul hMb_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one,
      Real.mul_rpow (div_nonneg (Real.rpow_nonneg hC0 p) hD.le) (Real.rpow_nonneg h1b.le _),
      Real.div_rpow (Real.rpow_nonneg hC0 p) hD.le,
      ← Real.rpow_mul hC0, mul_one_div_cancel hp.ne', Real.rpow_one,
      ← Real.rpow_mul h1b.le, show (p * s) * (1 / p) = s by field_simp [hp.ne']] at hr
    exact hr
  rw [← ENNReal.ofReal_toReal htail_lt_top.ne]
  refine ENNReal.ofReal_le_ofReal (hMb_le.trans ?_)
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h1b.le s)

/-- `(1) ⇒ (2)`: if `μ` is a locally finite Borel measure on `[0, 1)` such that
`H_μ : l_α^p → l_β^p` is bounded (`0 < p`, `α < p`, `-1 < β`), then `μ` is a
`[1 + (β - α) / p]`-Carleson measure. -/
theorem IsBoundedGenHilbertOp.isSCarlesonMeasure {p α β : ℝ}
    (hp : 0 < p) (hα : α < p) (hβ : -1 < β)
    {μ : Measure (Set.Ico (0 : ℝ) 1)} [IsLocallyFiniteMeasure μ]
    (h : IsBoundedGenHilbertOp μ p α β) :
    IsSCarlesonMeasure (1 + (β - α) / p) μ := by
  rcases ((isBoundedGenHilbertOp_def μ p α β).mp h).2 with ⟨C, hC0, hnorm⟩
  have hc1 : 0 < 1 + β := by linarith
  have hc2 : 0 < 1 - α / p := sub_pos.mpr ((div_lt_one hp).mpr hα)
  have hr2 : 0 < 1 + 2 / p := by positivity
  obtain ⟨d₁, _, hd₁, _, hZhu₁⟩ :=
    exists_tsum_pnat_rpow_mul_pow_asymp hc1 (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) p)
  obtain ⟨d₂, _, hd₂, _, hZhu₂⟩ :=
    exists_tsum_pnat_rpow_mul_pow_asymp hc2
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (1 + 2 / p))
  set K₁ : ℝ := p * max 1 ((1 / 2 : ℝ) ^ (p - 1))
  set K₂ : ℝ := (1 + 2 / p) * max 1 ((1 / 2 : ℝ) ^ ((1 + 2 / p) - 1))
  have hK₁ : 0 < K₁ := mul_pos hp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hK₂ : 0 < K₂ := mul_pos hr2 (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  set D : ℝ := d₁ * K₁ ^ (-(1 + β)) * (d₂ * K₂ ^ (-(1 - α / p))) ^ p
  have hD : 0 < D := by positivity
  set s : ℝ := 1 + (β - α) / p
  set C₁ : ℝ := C / D ^ (1 / p) + 1
  have hC₁ : 0 < C₁ := by positivity
  have htail_hi : ∀ b : ℝ, 1 / 2 ≤ b → b < 1 →
      μ {x : Set.Ico (0 : ℝ) 1 | b ≤ (x : ℝ)} ≤ ENNReal.ofReal (C₁ * (1 - b) ^ s) :=
    fun b hb0 hb1 ↦ tail_bound_ge_half_of_isBoundedGenHilbertOp hp hα hβ hC0 hd₁ hd₂ h hnorm
      (fun h1 h2 ↦ (hZhu₁ h1 h2).1) (fun h1 h2 ↦ (hZhu₂ h1 h2).1) hb0 hb1
  have hcompact : IsCompact {x : Set.Ico (0 : ℝ) 1 | (x : ℝ) ≤ 1 / 2} := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have himg : Subtype.val '' {x : Set.Ico (0 : ℝ) 1 | (x : ℝ) ≤ 1 / 2} =
        Set.Icc (0 : ℝ) (1 / 2) := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨⟨x, hx0, _⟩, hx1, rfl⟩
        exact ⟨hx0, hx1⟩
      · rintro ⟨hy0, hy1⟩
        exact ⟨⟨y, hy0, by linarith⟩, hy1, rfl⟩
    rw [himg]
    exact isCompact_Icc
  have hlo_lt_top : μ {x : Set.Ico (0 : ℝ) 1 | (x : ℝ) ≤ 1 / 2} < ⊤ :=
    hcompact.measure_lt_top
  have hhi_lt_top : μ {x : Set.Ico (0 : ℝ) 1 | (1 / 2 : ℝ) ≤ (x : ℝ)} < ⊤ :=
    (htail_hi (1 / 2) le_rfl (by norm_num)).trans_lt ENNReal.ofReal_lt_top
  have huniv_lt_top : μ Set.univ < ⊤ := by
    have hcov : (Set.univ : Set (Set.Ico (0 : ℝ) 1)) ⊆
        {x : Set.Ico (0 : ℝ) 1 | (x : ℝ) ≤ 1 / 2} ∪
          {x : Set.Ico (0 : ℝ) 1 | (1 / 2 : ℝ) ≤ (x : ℝ)} := fun x _ ↦ le_total (x : ℝ) (1 / 2)
    exact (measure_mono hcov).trans_lt ((measure_union_le _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hlo_lt_top, hhi_lt_top⟩))
  set M : ℝ := (μ Set.univ).toReal
  set m₀ : ℝ := min ((1 / 2 : ℝ) ^ s) 1
  have hm₀ : 0 < m₀ := lt_min (Real.rpow_pos_of_pos (by norm_num) s) zero_lt_one
  set C₂ : ℝ := max C₁ (M / m₀) + 1
  have hC₂ : 0 < C₂ := by positivity
  refine (isSCarlesonMeasure_def s μ).mpr ⟨C₂, hC₂, fun t ↦ ?_⟩
  by_cases ht : 1 / 2 ≤ (t : ℝ)
  · refine (htail_hi (t : ℝ) ht t.2.2).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (by linarith [le_max_left C₁ (M / m₀)])
      (Real.rpow_nonneg (sub_nonneg.mpr t.2.2.le) s)
  · push Not at ht
    have h1t_ge : (1 / 2 : ℝ) ≤ 1 - (t : ℝ) := by linarith
    have h1t_le : 1 - (t : ℝ) ≤ 1 := by linarith [t.2.1]
    have hpow_ge : m₀ ≤ (1 - (t : ℝ)) ^ s := by
      by_cases hs0 : 0 ≤ s
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) h1t_ge hs0)
      · push Not at hs0
        have h1 : (1 : ℝ) ≤ (1 - (t : ℝ)) ^ s := by
          simpa using Real.rpow_le_rpow_of_nonpos (by linarith) h1t_le hs0.le
        exact (min_le_right _ _).trans h1
    calc μ {x : Set.Ico (0 : ℝ) 1 | (t : ℝ) ≤ (x : ℝ)}
        ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = ENNReal.ofReal M := (ENNReal.ofReal_toReal huniv_lt_top.ne).symm
      _ ≤ ENNReal.ofReal ((M / m₀) * (1 - (t : ℝ)) ^ s) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_mul_eq_mul_div, le_div_iff₀ hm₀]
          exact mul_le_mul_of_nonneg_left hpow_ge ENNReal.toReal_nonneg
      _ ≤ ENNReal.ofReal (C₂ * (1 - (t : ℝ)) ^ s) := by
          refine ENNReal.ofReal_le_ofReal ?_
          exact mul_le_mul_of_nonneg_right (by linarith [le_max_right C₁ (M / m₀)])
            (Real.rpow_nonneg (by linarith) s)

/-- Sharpness of local finiteness at `0`: the infinite point mass `⊤ • δ_0` on `[0, 1)` induces the
zero generalized Hilbert operator (since `m + n ≥ 2`), hence is bounded on every `l_α^p → l_β^p`. -/
theorem isBoundedGenHilbertOp_top_dirac_zero {p α β : ℝ} (hp : 0 < p) :
    IsBoundedGenHilbertOp
      ((⊤ : ℝ≥0∞) • Measure.dirac (⟨0, Set.left_mem_Ico.mpr zero_lt_one⟩ : Set.Ico (0 : ℝ) 1))
      p α β := by
  let μ : Measure (Set.Ico (0 : ℝ) 1) :=
    (⊤ : ℝ≥0∞) • Measure.dirac (⟨0, Set.left_mem_Ico.mpr zero_lt_one⟩ : Set.Ico (0 : ℝ) 1)
  have hmom_zero : ∀ m n : ℕ+, borelMoment μ (m + n) = 0 := by
    intro m n
    rw [borelMoment_def]
    dsimp only [μ]
    rw [lintegral_smul_measure, lintegral_dirac']
    · have hge : 1 ≤ ((m + n : ℕ+) : ℕ) - 1 := by
        have hm := m.pos
        have hn := n.pos
        rw [PNat.add_coe]
        omega
      rw [zero_pow (by omega : ((m + n : ℕ+) : ℕ) - 1 ≠ 0), ENNReal.ofReal_zero, smul_zero]
    · exact (continuous_subtype_val.pow _).measurable.ennreal_ofReal
  have hop_zero : ∀ a : ℕ+ → ℝ, genHilbertOp μ a = 0 := by
    intro a
    ext m
    rw [genHilbertOp_def]
    simp [hmom_zero]
  refine (isBoundedGenHilbertOp_def μ p α β).mpr ⟨fun a _ ↦ ?_, 0, le_rfl, fun a _ ↦ ?_⟩
  · refine ⟨fun m ↦ ?_, ?_⟩
    · simp [hmom_zero]
    · rw [hop_zero a]
      exact MemWeightedLp.zero hp β
  · rw [hop_zero a, weightedLpNorm_zero hp β, zero_mul]

/-- The infinite point mass `⊤ • δ_0` is not an `s`-Carleson measure for any `s : ℝ`. -/
theorem not_isSCarlesonMeasure_top_dirac_zero (s : ℝ) :
    ¬ IsSCarlesonMeasure s
      ((⊤ : ℝ≥0∞) • Measure.dirac (⟨0, Set.left_mem_Ico.mpr zero_lt_one⟩ : Set.Ico (0 : ℝ) 1)) := by
  intro h
  have hfin := h.isFiniteMeasure
  have hlt := measure_lt_top
    ((⊤ : ℝ≥0∞) • Measure.dirac (⟨0, Set.left_mem_Ico.mpr zero_lt_one⟩ : Set.Ico (0 : ℝ) 1))
    Set.univ
  simp at hlt

/-! ### Main Characterization Theorem and Concrete Witnesses -/

/-- Main boundedness characterization: for `p > 1`, `-1 < α, β < p - 1`, and a locally finite
Borel measure `μ` on `[0, 1)`, the following are equivalent:
1. `H_μ : l_α^p → l_β^p` is bounded;
2. `μ` is a `[1 + (β - α) / p]`-Carleson measure on `[0, 1)`;
3. `μ` has `[1 + (β - α) / p]`-power moment decay `μ[n] = O(n ^ (-(1 + (β - α) / p)))`. -/
theorem tfae_isBoundedGenHilbertOp {p α β : ℝ}
    (hp : 1 < p) (hα0 : -1 < α) (hα1 : α < p - 1) (hβ0 : -1 < β) (hβ1 : β < p - 1)
    (μ : Measure (Set.Ico (0 : ℝ) 1)) [IsLocallyFiniteMeasure μ] :
    List.TFAE
      [IsBoundedGenHilbertOp μ p α β,
       IsSCarlesonMeasure (1 + (β - α) / p) μ,
       HasMomentDecay (1 + (β - α) / p) μ] := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hs : 0 < 1 + (β - α) / p := by
    rw [show 1 + (β - α) / p = (p + β - α) / p by field_simp [hp0.ne']; ring]
    exact div_pos (by linarith) hp0
  tfae_have 1 → 2 := fun h ↦ h.isSCarlesonMeasure hp0 (by linarith) hβ0
  tfae_have 2 → 3 := fun h ↦ h.hasMomentDecay hs
  tfae_have 3 → 1 := fun h ↦ h.isBoundedGenHilbertOp hp hα0 hα1 hβ0 hβ1
  tfae_finish

/-- Equivalence between boundedness of `H_μ : l_α^p → l_β^p` and the
`[1 + (β - α) / p]`-Carleson condition for `p > 1`, `-1 < α, β < p - 1`, and locally finite `μ`. -/
theorem isBoundedGenHilbertOp_iff_isSCarlesonMeasure {p α β : ℝ}
    (hp : 1 < p) (hα0 : -1 < α) (hα1 : α < p - 1) (hβ0 : -1 < β) (hβ1 : β < p - 1)
    (μ : Measure (Set.Ico (0 : ℝ) 1)) [IsLocallyFiniteMeasure μ] :
    IsBoundedGenHilbertOp μ p α β ↔ IsSCarlesonMeasure (1 + (β - α) / p) μ :=
  (tfae_isBoundedGenHilbertOp hp hα0 hα1 hβ0 hβ1 μ).out 1 2

/-- Equivalence between boundedness of `H_μ : l_α^p → l_β^p` and `[1 + (β - α) / p]`-power moment
decay for `p > 1`, `-1 < α, β < p - 1`, and locally finite `μ`. -/
theorem isBoundedGenHilbertOp_iff_hasMomentDecay {p α β : ℝ}
    (hp : 1 < p) (hα0 : -1 < α) (hα1 : α < p - 1) (hβ0 : -1 < β) (hβ1 : β < p - 1)
    (μ : Measure (Set.Ico (0 : ℝ) 1)) [IsLocallyFiniteMeasure μ] :
    IsBoundedGenHilbertOp μ p α β ↔ HasMomentDecay (1 + (β - α) / p) μ :=
  (tfae_isBoundedGenHilbertOp hp hα0 hα1 hβ0 hβ1 μ).out 1 3

/-- Diagonal intended-domain witness: Lebesgue measure `unitIcoVolume` satisfies all three
equivalent conditions of `tfae_isBoundedGenHilbertOp` for `p = 2, α = 0, β = 0`. -/
theorem isBoundedGenHilbertOp_unitIcoVolume_witness :
    IsBoundedGenHilbertOp unitIcoVolume 2 0 0 ∧
      IsSCarlesonMeasure (1 + (0 - 0) / 2) unitIcoVolume ∧
      HasMomentDecay (1 + (0 - 0) / 2) unitIcoVolume := by
  have hCar : IsSCarlesonMeasure (1 + (0 - 0) / 2) unitIcoVolume := by
    simpa using isSCarlesonMeasure_unitIcoVolume
  have htfae := tfae_isBoundedGenHilbertOp (p := 2) (α := 0) (β := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) unitIcoVolume
  exact ⟨(htfae.out 2 1).mp hCar, hCar, (htfae.out 2 3).mp hCar⟩

/-- Off-diagonal intended-domain witness: the density measure `(1 - t) ^ (1 / 2) dt` satisfies all
three equivalent conditions of `tfae_isBoundedGenHilbertOp` for `p = 2, α = -1/2, β = 1/2`. -/
theorem isBoundedGenHilbertOp_offDiag_witness :
    let μ := densityMeasure (fun t : Set.Ico (0 : ℝ) 1 ↦ (1 - (t : ℝ)) ^ (1 / 2 : ℝ))
    IsBoundedGenHilbertOp μ 2 (-(1 / 2)) (1 / 2) ∧
      IsSCarlesonMeasure (1 + (1 / 2 - -(1 / 2)) / 2) μ ∧
      HasMomentDecay (1 + (1 / 2 - -(1 / 2)) / 2) μ := by
  intro μ
  have hCar : IsSCarlesonMeasure (1 + (1 / 2 - -(1 / 2)) / 2) μ := by
    refine (isSCarlesonMeasure_def _ μ).mpr ⟨1, zero_lt_one, fun t ↦ ?_⟩
    have hmeas : MeasurableSet {x : Set.Ico (0 : ℝ) 1 | (t : ℝ) ≤ (x : ℝ)} :=
      measurableSet_le measurable_const measurable_subtype_coe
    have h1t : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2.le
    have h1t_pos : 0 < 1 - (t : ℝ) := sub_pos.mpr t.2.2
    dsimp only [μ]
    rw [densityMeasure_def, withDensity_apply _ hmeas, one_mul]
    calc ∫⁻ x in {x : Set.Ico (0 : ℝ) 1 | (t : ℝ) ≤ (x : ℝ)},
          ENNReal.ofReal ((1 - (x : ℝ)) ^ (1 / 2 : ℝ)) ∂unitIcoVolume
        ≤ ∫⁻ _ in {x : Set.Ico (0 : ℝ) 1 | (t : ℝ) ≤ (x : ℝ)},
            ENNReal.ofReal ((1 - (t : ℝ)) ^ (1 / 2 : ℝ)) ∂unitIcoVolume := by
          refine setLIntegral_mono_ae' hmeas (ae_of_all _ fun x hx ↦ ENNReal.ofReal_le_ofReal ?_)
          exact Real.rpow_le_rpow (sub_nonneg.mpr x.2.2.le) (by linarith [Set.mem_ofPred_eq.mp hx])
            (by norm_num)
      _ = ENNReal.ofReal ((1 - (t : ℝ)) ^ (1 / 2 : ℝ)) *
            unitIcoVolume {x : Set.Ico (0 : ℝ) 1 | (t : ℝ) ≤ (x : ℝ)} := setLIntegral_const _ _
      _ = ENNReal.ofReal ((1 - (t : ℝ)) ^ (1 + (1 / 2 - -(1 / 2) : ℝ) / 2)) := by
          rw [unitIcoVolume_tail, ← ENNReal.ofReal_mul (Real.rpow_nonneg h1t _)]
          congr 1
          calc (1 - (t : ℝ)) ^ (1 / 2 : ℝ) * (1 - (t : ℝ))
              = (1 - (t : ℝ)) ^ (1 / 2 : ℝ) * (1 - (t : ℝ)) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (1 - (t : ℝ)) ^ ((1 / 2 : ℝ) + 1) := (Real.rpow_add h1t_pos _ _).symm
            _ = (1 - (t : ℝ)) ^ (1 + (1 / 2 - -(1 / 2) : ℝ) / 2) := by congr 1; norm_num
  have : IsFiniteMeasure μ := hCar.isFiniteMeasure
  have htfae := tfae_isBoundedGenHilbertOp (p := 2) (α := -(1 / 2)) (β := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) μ
  exact ⟨(htfae.out 2 1).mp hCar, hCar, (htfae.out 2 3).mp hCar⟩

end Papers.arxiv_2104_04949
