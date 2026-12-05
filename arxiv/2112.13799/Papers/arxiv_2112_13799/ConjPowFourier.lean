module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John J. F. Fournier, Dean Vrecko, "Minimal
   Fourier majorants in $L^p$", arXiv:2112.13799, https://arxiv.org/abs/2112.13799. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13799.ConjPowContinuity

import PaperLib.Analysis.Fourier.Summability.Convergence
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fourier Supports, Positivity, and Cesàro Approximation for $(\overline{G})^{j-1} G^j$

Formalizes the Fourier-analytic properties of `conjPowFactor j G` needed in Sections 1, 3, and 4
of John J. F. Fournier and Dean Vrecko, *"Minimal Fourier majorants in $L^p$"*
(`arXiv:2112.13799`, 2021-12-24):

* trigonometric polynomial closure and frequency support (`isTrigPoly_conjPowFactor`,
  `support_conjPowFactor_trigExpSum`),
* preservation of `HasNonnegFourierCoeff` via Cesàro means (`hasNonnegFourierCoeff_conjPowFactor`,
  `HasNonnegFourierCoeff.conjPowFactor`),
* the Section 4 positivity bound `fourierCoeff_conjPowFactor_ge` (`\eqref{eq:eFFhat}`) and
  support deduction `support_subset_of_slack` (`\eqref{eq:slack}`).

## Source correspondence

* Section 3 (L1889–1905)
* Section 4 (L2560–2668)

## Formalization Notes

None in this module.
-/

@[expose] public section

open MeasureTheory Filter Metric
open scoped ENNReal Topology ComplexConjugate

namespace Papers.arxiv_2112_13799

section TrigPolyConvolutions

variable {T : ℝ}

private lemma conj_trigExpSum (S : Finset ℤ) (d : ℤ → ℂ) :
    (fun x : AddCircle T ↦ starRingEnd ℂ (AddCircle.trigExpSum S d x)) =
      AddCircle.trigExpSum (S.image (-·)) (fun n ↦ starRingEnd ℂ (d (-n))) := by
  ext x
  rw [AddCircle.trigExpSum_apply, AddCircle.trigExpSum_apply, map_sum,
    Finset.sum_image (fun a _ b _ h ↦ neg_inj.mp h)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_mul, neg_neg, ← fourier_neg]

private lemma trigExpSum_mul (A B : Finset ℤ) (c₁ c₂ : ℤ → ℂ) :
    AddCircle.trigExpSum (T := T) A c₁ * AddCircle.trigExpSum (T := T) B c₂ =
      AddCircle.trigExpSum ((A ×ˢ B).image fun p ↦ p.1 + p.2)
        fun n ↦ ∑ p ∈ (A ×ˢ B).filter fun p ↦ p.1 + p.2 = n, c₁ p.1 * c₂ p.2 := by
  ext x
  rw [Pi.mul_apply, AddCircle.trigExpSum_apply, AddCircle.trigExpSum_apply,
    AddCircle.trigExpSum_apply, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [← Finset.sum_fiberwise_of_maps_to (s := A ×ˢ B)
    (t := (A ×ˢ B).image fun p ↦ p.1 + p.2) (g := fun p ↦ p.1 + p.2)
    (fun p hp ↦ Finset.mem_image_of_mem _ hp)
    (f := fun p : ℤ × ℤ ↦ c₁ p.1 * fourier p.1 x * (c₂ p.2 * fourier p.2 x))]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with hpn
  · rw [← hpn, fourier_add]; ring
  · simp

private lemma isTrigPoly_mul {f g : AddCircle T → ℂ} (hf : IsTrigPoly f) (hg : IsTrigPoly g) :
    IsTrigPoly (f * g) := by
  rcases hf with ⟨A, c₁, rfl⟩
  rcases hg with ⟨B, c₂, rfl⟩
  exact ⟨_, _, trigExpSum_mul A B c₁ c₂⟩

private lemma isTrigPoly_conj {f : AddCircle T → ℂ} (hf : IsTrigPoly f) :
    IsTrigPoly (fun x ↦ starRingEnd ℂ (f x)) := by
  rcases hf with ⟨S, d, rfl⟩
  exact ⟨_, _, conj_trigExpSum S d⟩

private lemma isTrigPoly_pow {f : AddCircle T → ℂ} (hf : IsTrigPoly f) (k : ℕ) :
    IsTrigPoly (f ^ k) := by
  induction k with
  | zero =>
    refine ⟨{0}, fun _ ↦ 1, funext fun x ↦ ?_⟩
    simp [AddCircle.trigExpSum_apply]
  | succ m ih =>
    rw [pow_succ]
    exact isTrigPoly_mul ih hf

theorem isTrigPoly_conjPowFactor (j : ℕ) {g : AddCircle T → ℂ} (hg : IsTrigPoly g) :
    IsTrigPoly (conjPowFactor j g) := by
  have heq : conjPowFactor j g =
      (fun x ↦ starRingEnd ℂ (g x)) ^ (j - 1) * g ^ j := by
    ext x; simp [conjPowFactor_apply]
  rw [heq]
  exact isTrigPoly_mul (isTrigPoly_pow (isTrigPoly_conj hg) (j - 1)) (isTrigPoly_pow hg j)

variable [Fact (0 < T)]

private lemma hasNonnegFourierCoeff_pow_of_trigPoly {f : AddCircle T → ℂ}
    (hf : IsTrigPoly f) (hf_nn : HasNonnegFourierCoeff f) (k : ℕ) :
    HasNonnegFourierCoeff (f ^ k) := by
  induction k with
  | zero =>
    intro n
    have h0 : (f ^ 0 : AddCircle T → ℂ) = fun _ ↦ 1 := rfl
    rw [h0, fourierCoeff_const, Pi.single_apply]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ]
    exact ih.mul_of_memLp_two ((isTrigPoly_pow hf m).memLp 2) (hf.memLp 2) hf_nn

private lemma support_trigExpSum_pow (S : Finset ℤ) (d : ℤ → ℂ) (k : ℕ) (n : ℤ)
    (hn : fourierCoeff ((AddCircle.trigExpSum (T := T) S d) ^ k) n ≠ 0) :
    ∃ a : Fin k → ℤ, (∀ i, a i ∈ S) ∧ (∑ i, a i) = n := by
  induction k generalizing n with
  | zero =>
    have h0 : (AddCircle.trigExpSum (T := T) S d ^ 0 : AddCircle T → ℂ) = fun _ ↦ 1 := rfl
    rw [h0, fourierCoeff_const, Pi.single_apply] at hn
    have hn0 : n = 0 := by by_contra hne; exact hn (by simp [hne])
    exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp [hn0]⟩
  | succ m ih =>
    have hpow : (AddCircle.trigExpSum (T := T) S d) ^ (m + 1) =
        (AddCircle.trigExpSum (T := T) S d) * (AddCircle.trigExpSum (T := T) S d) ^ m := by
      rw [pow_succ']
    rw [hpow] at hn
    have hhas := ((AddCircle.memLp_trigExpSum (T := T) S d 2).hasSum_fourierCoeff_mul
      ((isTrigPoly_pow (isTrigPoly_trigExpSum S d) m).memLp 2) n)
    have hne_term : ∃ m₀ : ℤ, fourierCoeff (AddCircle.trigExpSum (T := T) S d) m₀ *
        fourierCoeff ((AddCircle.trigExpSum (T := T) S d) ^ m) (n - m₀) ≠ 0 := by
      by_contra h0
      push Not at h0
      have hfun : (fun m₀ : ℤ ↦ fourierCoeff (AddCircle.trigExpSum (T := T) S d) m₀ *
          fourierCoeff ((AddCircle.trigExpSum (T := T) S d) ^ m) (n - m₀)) = fun _ ↦ 0 :=
        funext h0
      exact hn (hhas.unique (hfun ▸ hasSum_zero))
    obtain ⟨m₀, hm₀⟩ := hne_term
    have hm₁ : m₀ ∈ S := by
      rw [AddCircle.fourierCoeff_trigExpSum] at hm₀
      by_contra hns
      simp [hns] at hm₀
    have hm₂ : fourierCoeff ((AddCircle.trigExpSum (T := T) S d) ^ m) (n - m₀) ≠ 0 :=
      right_ne_zero_of_mul hm₀
    obtain ⟨a, haS, hasum⟩ := ih (n - m₀) hm₂
    refine ⟨Fin.cons m₀ a, Fin.cases hm₁ haS, ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, hasum]
    ring

theorem support_conjPowFactor_trigExpSum (j : ℕ) (S : Finset ℤ) (d : ℤ → ℂ) (n : ℤ)
    (hn : fourierCoeff (conjPowFactor j (AddCircle.trigExpSum (T := T) S d)) n ≠ 0) :
    n ∈ sumCopiesDiff j (S : Set ℤ) := by
  have heq : conjPowFactor j (AddCircle.trigExpSum (T := T) S d) =
      (AddCircle.trigExpSum (S.image (-·)) (fun k ↦ starRingEnd ℂ (d (-k)))) ^ (j - 1) *
        (AddCircle.trigExpSum S d) ^ j := by
    ext x
    rw [conjPowFactor_apply, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, ← conj_trigExpSum S d]
  rw [heq] at hn
  have hhas :=
    ((isTrigPoly_pow (isTrigPoly_trigExpSum (T := T) (S.image (-·))
      (fun k ↦ starRingEnd ℂ (d (-k)))) (j - 1)).memLp 2)
    |>.hasSum_fourierCoeff_mul ((isTrigPoly_pow (isTrigPoly_trigExpSum (T := T) S d) j).memLp 2) n
  have hne_term : ∃ m₀ : ℤ,
      fourierCoeff ((AddCircle.trigExpSum (T := T) (S.image (-·))
        (fun k ↦ starRingEnd ℂ (d (-k)))) ^ (j - 1)) m₀ *
      fourierCoeff ((AddCircle.trigExpSum (T := T) S d) ^ j) (n - m₀) ≠ 0 := by
    by_contra h0
    push Not at h0
    have hfun : (fun m₀ : ℤ ↦
        fourierCoeff ((AddCircle.trigExpSum (T := T) (S.image (-·))
          (fun k ↦ starRingEnd ℂ (d (-k)))) ^ (j - 1)) m₀ *
        fourierCoeff ((AddCircle.trigExpSum (T := T) S d) ^ j) (n - m₀)) = fun _ ↦ 0 :=
      funext h0
    exact hn (hhas.unique (hfun ▸ hasSum_zero))
  obtain ⟨m₀, hm₀⟩ := hne_term
  obtain ⟨b', hb'S, hb'sum⟩ := support_trigExpSum_pow (S.image (-·)) _ (j - 1) m₀
    (left_ne_zero_of_mul hm₀)
  obtain ⟨a, haS, hasum⟩ := support_trigExpSum_pow S d j (n - m₀)
    (right_ne_zero_of_mul hm₀)
  refine ⟨a, fun k ↦ -b' k, fun i ↦ haS i, fun k ↦ ?_, ?_⟩
  · obtain ⟨s, hs, hsk⟩ := Finset.mem_image.mp (hb'S k)
    simpa [← hsk] using hs
  · rw [Finset.sum_neg_distrib, hb'sum, hasum]
    ring

theorem hasNonnegFourierCoeff_conjPowFactor_of_trigPoly (j : ℕ) {g : AddCircle T → ℂ}
    (hg : IsTrigPoly g) (hg_nn : HasNonnegFourierCoeff g) :
    HasNonnegFourierCoeff (conjPowFactor j g) := by
  have heq : conjPowFactor j g = (fun x ↦ starRingEnd ℂ (g x)) ^ (j - 1) * g ^ j := by
    ext x; simp [conjPowFactor_apply]
  rw [heq]
  exact (hasNonnegFourierCoeff_pow_of_trigPoly (isTrigPoly_conj hg)
      (hg_nn.conj hg.integrable) (j - 1)).mul_of_memLp_two
    ((isTrigPoly_pow (isTrigPoly_conj hg) (j - 1)).memLp 2)
    ((isTrigPoly_pow hg j).memLp 2)
    (hasNonnegFourierCoeff_pow_of_trigPoly hg hg_nn j)

private lemma fourierCoeff_conjPowFactor_ge_of_trigPoly {j : ℕ} (hj : 1 ≤ j)
    {g : AddCircle T → ℂ} (hg : IsTrigPoly g) (hg_nn : HasNonnegFourierCoeff g) (n : ℤ) :
    (fourierCoeff g n).re *
        (∫ x, ‖g x‖ ^ (2 * (j - 1)) ∂AddCircle.haarAddCircle) ≤
      (fourierCoeff (conjPowFactor j g) n).re := by
  let q_pow : AddCircle T → ℂ := fun x ↦ (starRingEnd ℂ (g x) * g x) ^ (j - 1)
  have hsq : IsTrigPoly (fun x ↦ starRingEnd ℂ (g x) * g x) :=
    isTrigPoly_mul (isTrigPoly_conj hg) hg
  have hsq_nn : HasNonnegFourierCoeff (fun x ↦ starRingEnd ℂ (g x) * g x) :=
    (hg_nn.conj hg.integrable).mul_of_memLp_two
      ((isTrigPoly_conj hg).memLp 2) (hg.memLp 2) hg_nn
  have hq_trig : IsTrigPoly q_pow := isTrigPoly_pow hsq (j - 1)
  have hq_nn : HasNonnegFourierCoeff q_pow :=
    hasNonnegFourierCoeff_pow_of_trigPoly hsq hsq_nn (j - 1)
  have heq : conjPowFactor j g = q_pow * g := by
    ext x
    simp only [conjPowFactor_apply, q_pow, Pi.mul_apply, mul_pow]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj)
    rw [Nat.succ_sub_one, pow_succ]
    ring
  have hhas := ((hq_trig.memLp 2).hasSum_fourierCoeff_mul (hg.memLp 2) n)
  have hre_has : HasSum (fun m : ℤ ↦
      (fourierCoeff q_pow m * fourierCoeff g (n - m)).re)
      (fourierCoeff (conjPowFactor j g) n).re := by
    rw [heq]
    exact Complex.reCLM.hasSum hhas
  have hterm_nn : ∀ m : ℤ, 0 ≤ (fourierCoeff q_pow m * fourierCoeff g (n - m)).re := fun m ↦ by
    rw [Complex.mul_re, (hq_nn m).1, (hg_nn (n - m)).1, mul_zero, sub_zero]
    exact mul_nonneg (hq_nn m).2 (hg_nn (n - m)).2
  have h0_le := hre_has.summable.le_tsum 0 (fun m _ ↦ hterm_nn m)
  rw [hre_has.tsum_eq, sub_zero] at h0_le
  have hq0 : fourierCoeff q_pow 0 =
      ((∫ x, ‖g x‖ ^ (2 * (j - 1)) ∂AddCircle.haarAddCircle : ℝ) : ℂ) := by
    rw [fourierCoeff]
    have hfun : (fun x : AddCircle T ↦ fourier (-0 : ℤ) x • q_pow x) =
        fun x ↦ ((‖g x‖ ^ (2 * (j - 1)) : ℝ) : ℂ) := by
      ext x
      simp only [q_pow, neg_zero, fourier_zero, one_smul]
      rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← pow_mul, mul_comm 2]
    rw [hfun, integral_complex_ofReal]
  rw [hq0, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, (hg_nn n).1, mul_zero, sub_zero,
    mul_comm] at h0_le
  exact h0_le

theorem hasNonnegFourierCoeff_circleCesaroMean {g : AddCircle T → ℂ}
    (hg : Integrable g AddCircle.haarAddCircle) (hg_nn : HasNonnegFourierCoeff g) (N : ℕ) :
    HasNonnegFourierCoeff (AddCircle.circleCesaroMean N g) := by
  have hm := (isFourierMajorant_self_iff_hasNonnegFourierCoeff g).mpr ⟨hg, hg_nn⟩
  have hmN := isFourierMajorant_circleCesaroMean hm N
  exact ((isFourierMajorant_self_iff_hasNonnegFourierCoeff _).mp hmN).2

theorem isTrigPoly_circleCesaroMean (N : ℕ) (g : AddCircle T → ℂ) :
    IsTrigPoly (AddCircle.circleCesaroMean N g) := by
  refine ⟨Finset.Ioo (-(N : ℤ)) N,
    fun m ↦ ((1 - |(m : ℝ)| / N : ℝ) : ℂ) * fourierCoeff g m, funext fun x ↦ ?_⟩
  rw [AddCircle.circleCesaroMean_eq_sum, AddCircle.trigExpSum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_eq_mul, smul_eq_mul]; ring

theorem tendsto_fourierCoeff_circleCesaroMean {g : AddCircle T → ℂ} (n : ℤ) :
    Tendsto (fun N : ℕ ↦ fourierCoeff (AddCircle.circleCesaroMean (T := T) N g) n) atTop
      (𝓝 (fourierCoeff g n)) := by
  have heq : (fun N : ℕ ↦ fourierCoeff (AddCircle.circleCesaroMean (T := T) N g) n) =ᶠ[atTop]
      fun N : ℕ ↦ ((1 - |(n : ℝ)| / N : ℝ) : ℂ) * fourierCoeff g n := by
    refine eventually_atTop.mpr ⟨n.natAbs + 1, fun N hN ↦ ?_⟩
    have hmem : n ∈ Finset.Ioo (-(N : ℤ)) N := by rw [Finset.mem_Ioo]; omega
    have hce : AddCircle.circleCesaroMean (T := T) N g =
        AddCircle.trigExpSum (Finset.Ioo (-(N : ℤ)) N)
          (fun m ↦ ((1 - |(m : ℝ)| / N : ℝ) : ℂ) * fourierCoeff g m) := by
      ext x
      rw [AddCircle.circleCesaroMean_eq_sum, AddCircle.trigExpSum_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [smul_eq_mul, smul_eq_mul]; ring
    dsimp only
    rw [hce, AddCircle.fourierCoeff_trigExpSum, ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
  have htend_sc : Tendsto (fun N : ℕ ↦ (1 - |(n : ℝ)| / N : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ ↦ |(n : ℝ)| / N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub h0
  have htend : Tendsto (fun N : ℕ ↦ ((1 - |(n : ℝ)| / N : ℝ) : ℂ) * fourierCoeff g n)
      atTop (𝓝 (1 * fourierCoeff g n)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp htend_sc).mul tendsto_const_nhds
  rw [one_mul] at htend
  exact htend.congr' heq.symm

theorem tendsto_eLpNorm_conjPowFactor_circleCesaroMean_sub {j : ℕ} (hj : 1 < j)
    {G : AddCircle T → ℂ} (hG : MemLp G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle) :
    Tendsto (fun N : ℕ ↦ (eLpNorm (fun x ↦ conjPowFactor j (AddCircle.circleCesaroMean N G) x -
        conjPowFactor j G x) (ENNReal.ofReal (specialExponent j))
        AddCircle.haarAddCircle).toReal) atTop (𝓝 0) := by
  have hpq := holderConjugate_specialExponent hj
  have h2j1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (j : ℝ)) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [hpq.symm.lt])
  let gN := fun N : ℕ ↦ AddCircle.circleCesaroMean (T := T) N G
  have hgN_mem : ∀ N, MemLp (gN N) (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle :=
    fun N ↦ (isTrigPoly_circleCesaroMean N G).memLp _
  have htend_2j : Tendsto (fun N ↦ (eLpNorm (gN N - G) (ENNReal.ofReal (2 * (j : ℝ)))
        AddCircle.haarAddCircle).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (AddCircle.tendsto_eLpNorm_circleCesaroMean_sub h2j1 ENNReal.ofReal_ne_top hG)
  have hle : ∀ N, (eLpNorm (fun x ↦ conjPowFactor j (gN N) x - conjPowFactor j G x)
        (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle).toReal ≤
      ((2 * j - 1 : ℕ) : ℝ) *
        (eLpNorm (gN N - G) (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal *
        (2 * (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal) ^
          (2 * j - 2) := fun N ↦ by
    have hces : (eLpNorm (gN N) (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ≤
        (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal :=
      ENNReal.toReal_mono hG.eLpNorm_ne_top (AddCircle.eLpNorm_circleCesaroMean_le h2j1 N hG)
    have hsum_le : (eLpNorm (gN N) (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal +
          (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ≤
        2 * (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal := by
      linarith
    have hpow_le : ((eLpNorm (gN N) (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal +
          (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal) ^
            (2 * j - 2) ≤
        (2 * (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal) ^
          (2 * j - 2) :=
      pow_le_pow_left₀ (by positivity) hsum_le (2 * j - 2)
    exact (eLpNorm_conjPowFactor_sub_le hj (hgN_mem N) hG).trans
      (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  have h0 : Tendsto (fun N ↦ ((2 * j - 1 : ℕ) : ℝ) *
      (eLpNorm (gN N - G) (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal *
      (2 * (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal) ^
        (2 * j - 2)) atTop (𝓝 0) := by
    simpa using (htend_2j.const_mul ((2 * j - 1 : ℕ) : ℝ)).mul_const
      ((2 * (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal) ^
        (2 * j - 2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun _ ↦ ENNReal.toReal_nonneg) hle

theorem tendsto_fourierCoeff_conjPowFactor_circleCesaroMean {j : ℕ} (hj : 1 < j)
    {G : AddCircle T → ℂ} (hG : MemLp G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (n : ℤ) :
    Tendsto (fun N : ℕ ↦ fourierCoeff (conjPowFactor j (AddCircle.circleCesaroMean N G)) n)
      atTop (𝓝 (fourierCoeff (conjPowFactor j G) n)) := by
  have hpq := holderConjugate_specialExponent hj
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (specialExponent j) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.lt.le
  have hp_mem_G := memLp_conjPowFactor hj hG
  have htend_p := tendsto_eLpNorm_conjPowFactor_circleCesaroMean_sub hj hG
  have hbound : ∀ N, ‖fourierCoeff (conjPowFactor j (AddCircle.circleCesaroMean N G)) n -
        fourierCoeff (conjPowFactor j G) n‖ ≤
      (eLpNorm (fun x ↦ conjPowFactor j (AddCircle.circleCesaroMean N G) x -
        conjPowFactor j G x) (ENNReal.ofReal (specialExponent j))
        AddCircle.haarAddCircle).toReal := fun N ↦ by
    have h1 : Fact (1 ≤ ENNReal.ofReal (specialExponent j)) := ⟨hp1⟩
    have hmN := memLp_conjPowFactor hj ((isTrigPoly_circleCesaroMean N G).memLp _)
    have hlip := norm_fourierCoeff_sub_le_norm
      (hmN.toLp (conjPowFactor j (AddCircle.circleCesaroMean N G)))
      (hp_mem_G.toLp (conjPowFactor j G)) n
    rw [fourierCoeff_congr_ae hmN.coeFn_toLp, fourierCoeff_congr_ae hp_mem_G.coeFn_toLp] at hlip
    refine hlip.trans_eq ?_
    rw [Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub
      (hmN.toLp (conjPowFactor j (AddCircle.circleCesaroMean N G)))
      (hp_mem_G.toLp (conjPowFactor j G)),
      hmN.coeFn_toLp, hp_mem_G.coeFn_toLp] with x hsub h1' h2'
    rw [hsub, Pi.sub_apply, h1', h2']
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_p
    (fun _ ↦ norm_nonneg _) hbound

theorem hasNonnegFourierCoeff_conjPowFactor {j : ℕ} (hj : 1 < j) {G : AddCircle T → ℂ}
    (hG : MemLp G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (hG_nn : HasNonnegFourierCoeff G) :
    HasNonnegFourierCoeff (conjPowFactor j G) := by
  have hpq := holderConjugate_specialExponent hj
  have h2j1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (j : ℝ)) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [hpq.symm.lt])
  have hG_int : Integrable G AddCircle.haarAddCircle := hG.integrable h2j1
  have hgN_nn : ∀ N, HasNonnegFourierCoeff (conjPowFactor j (AddCircle.circleCesaroMean N G)) :=
    fun N ↦ hasNonnegFourierCoeff_conjPowFactor_of_trigPoly j (isTrigPoly_circleCesaroMean N G)
      (hasNonnegFourierCoeff_circleCesaroMean hG_int hG_nn N)
  intro n
  have hfc := tendsto_fourierCoeff_conjPowFactor_circleCesaroMean hj hG n
  have him_lim : Tendsto
      (fun N ↦ (fourierCoeff (conjPowFactor j (AddCircle.circleCesaroMean N G)) n).im)
      atTop (𝓝 (fourierCoeff (conjPowFactor j G) n).im) :=
    (Complex.continuous_im.continuousAt.tendsto).comp hfc
  have hre_lim : Tendsto
      (fun N ↦ (fourierCoeff (conjPowFactor j (AddCircle.circleCesaroMean N G)) n).re)
      atTop (𝓝 (fourierCoeff (conjPowFactor j G) n).re) :=
    (Complex.continuous_re.continuousAt.tendsto).comp hfc
  exact ⟨tendsto_nhds_unique him_lim (tendsto_const_nhds.congr fun N ↦ (hgN_nn N n).1.symm),
    ge_of_tendsto hre_lim (Eventually.of_forall fun N ↦ (hgN_nn N n).2)⟩

theorem HasNonnegFourierCoeff.conjPowFactor {j : ℕ} (hj : 1 < j) {G : AddCircle T → ℂ}
    (hG : MemLp G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (hG_nn : HasNonnegFourierCoeff G) :
    HasNonnegFourierCoeff (Papers.arxiv_2112_13799.conjPowFactor j G) :=
  hasNonnegFourierCoeff_conjPowFactor hj hG hG_nn

/-- Section 4 inequality `\eqref{eq:eFFhat}` (L2607–2614): for `1 < j`, `G ∈ L^{2j}` with
`HasNonnegFourierCoeff G`, every frequency `n` satisfies
`(fourierCoeff G n).re * ∫ ‖G‖^(2*(j-1)) ≤ (fourierCoeff (conjPowFactor j G) n).re`. -/
theorem fourierCoeff_conjPowFactor_ge {j : ℕ} (hj : 1 < j) {G : AddCircle T → ℂ}
    (hG : MemLp G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (hG_nn : HasNonnegFourierCoeff G) (n : ℤ) :
    (fourierCoeff G n).re *
        (∫ x, ‖G x‖ ^ (2 * (j - 1)) ∂AddCircle.haarAddCircle) ≤
      (fourierCoeff (conjPowFactor j G) n).re := by
  have hpq := holderConjugate_specialExponent hj
  have h2j1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (j : ℝ)) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [hpq.symm.lt])
  have hG_int : Integrable G AddCircle.haarAddCircle := hG.integrable h2j1
  let r : ℝ := 2 * ((j - 1 : ℕ) : ℝ)
  have hr2 : 2 ≤ r := by
    have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    dsimp only [r]
    rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    linarith
  have hr_pos : 0 < r := by linarith
  have hr_le_2j : ENNReal.ofReal r ≤ ENNReal.ofReal (2 * (j : ℝ)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [r]
    rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    linarith
  have hr1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hG_r : MemLp G (ENNReal.ofReal r) AddCircle.haarAddCircle := hG.mono_exponent hr_le_2j
  let gN := fun N : ℕ ↦ AddCircle.circleCesaroMean (T := T) N G
  have htend_r : Tendsto (fun N ↦ (eLpNorm (gN N - G) (ENNReal.ofReal r)
        AddCircle.haarAddCircle).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (AddCircle.tendsto_eLpNorm_circleCesaroMean_sub hr1 ENNReal.ofReal_ne_top hG_r)
  have htend_int_r : Tendsto (fun N ↦ ∫ x, ‖gN N x‖ ^ (2 * (j - 1)) ∂AddCircle.haarAddCircle)
      atTop (𝓝 (∫ x, ‖G x‖ ^ (2 * (j - 1)) ∂AddCircle.haarAddCircle)) := by
    have hnorm_lim : Tendsto (fun N ↦ (eLpNorm (gN N) (ENNReal.ofReal r)
          AddCircle.haarAddCircle).toReal) atTop
        (𝓝 (eLpNorm G (ENNReal.ofReal r) AddCircle.haarAddCircle).toReal) := by
      have h1 : Fact (1 ≤ ENNReal.ofReal r) := ⟨hr1⟩
      have hbound : ∀ N, |(eLpNorm (gN N) (ENNReal.ofReal r) AddCircle.haarAddCircle).toReal -
            (eLpNorm G (ENNReal.ofReal r) AddCircle.haarAddCircle).toReal| ≤
          (eLpNorm (gN N - G) (ENNReal.ofReal r) AddCircle.haarAddCircle).toReal := fun N ↦ by
        have hmN := (isTrigPoly_circleCesaroMean N G).memLp (ENNReal.ofReal r)
        have hrev := abs_norm_sub_norm_le (hmN.toLp (gN N)) (hG_r.toLp G)
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hmN.coeFn_toLp,
          eLpNorm_congr_ae hG_r.coeFn_toLp] at hrev
        refine hrev.trans_eq ?_
        rw [Lp.norm_def]
        congr 1
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (hmN.toLp (gN N)) (hG_r.toLp G), hmN.coeFn_toLp,
          hG_r.coeFn_toLp] with x hsub h1' h2'
        rw [hsub, Pi.sub_apply, h1', h2']
        rfl
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_r
        (fun _ ↦ norm_nonneg _) hbound
    have hpow_lim := hnorm_lim.pow (2 * (j - 1))
    have hpow_eq : ∀ u : AddCircle T → ℂ,
        MemLp u (ENNReal.ofReal r) AddCircle.haarAddCircle →
        (eLpNorm u (ENNReal.ofReal r) AddCircle.haarAddCircle).toReal ^ (2 * (j - 1)) =
          ∫ x, ‖u x‖ ^ (2 * (j - 1)) ∂AddCircle.haarAddCircle := fun u hu ↦ by
      rw [hu.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hr_pos).ne'
          ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hr_pos.le]
      have hint_eq : (∫ x, ‖u x‖ ^ r ∂AddCircle.haarAddCircle) =
          ∫ x, ‖u x‖ ^ (2 * (j - 1)) ∂AddCircle.haarAddCircle := by
        congr 1 with x
        rw [show r = ((2 * (j - 1) : ℕ) : ℝ) by dsimp only [r]; push_cast; rfl,
          Real.rpow_natCast]
      have hi_nn : 0 ≤ ∫ x, ‖u x‖ ^ (2 * (j - 1)) ∂AddCircle.haarAddCircle :=
        integral_nonneg fun _ ↦ by positivity
      rw [hint_eq, ENNReal.toReal_ofReal (Real.rpow_nonneg hi_nn _),
        ← Real.rpow_natCast _ (2 * (j - 1)), ← Real.rpow_mul hi_nn,
        show r⁻¹ * ((2 * (j - 1) : ℕ) : ℝ) = 1 by
          have hr_eq : ((2 * (j - 1) : ℕ) : ℝ) = r := by dsimp only [r]; push_cast; rfl
          rw [hr_eq, inv_mul_cancel₀ hr_pos.ne'],
        Real.rpow_one]
    exact hpow_lim.congr' (Eventually.of_forall fun N ↦ hpow_eq (gN N)
      ((isTrigPoly_circleCesaroMean N G).memLp _)) |>.trans (by rw [hpow_eq G hG_r])
  have htend_rhs : Tendsto (fun N ↦ (fourierCoeff (conjPowFactor j (gN N)) n).re) atTop
      (𝓝 (fourierCoeff (conjPowFactor j G) n).re) :=
    (Complex.continuous_re.continuousAt.tendsto).comp
      (tendsto_fourierCoeff_conjPowFactor_circleCesaroMean hj hG n)
  have htend_lhs : Tendsto (fun N ↦ (fourierCoeff (gN N) n).re *
        ∫ x, ‖gN N x‖ ^ (2 * (j - 1)) ∂AddCircle.haarAddCircle) atTop
      (𝓝 ((fourierCoeff G n).re * ∫ x, ‖G x‖ ^ (2 * (j - 1)) ∂AddCircle.haarAddCircle)) :=
    ((Complex.continuous_re.continuousAt.tendsto).comp
      (tendsto_fourierCoeff_circleCesaroMean (T := T) n)).mul htend_int_r
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall fun N ↦
    fourierCoeff_conjPowFactor_ge_of_trigPoly hj.le (isTrigPoly_circleCesaroMean N G)
      (hasNonnegFourierCoeff_circleCesaroMean hG_int hG_nn N) n)

/-- Section 4 support deduction (L2560–2668): for `p' = 2j` (`1 < j`), Fourier nonnegativity and
complementary slackness `\eqref{eq:slack}` imply `fourierCoeff G n = 0` wherever `c n = 0`. -/
theorem support_subset_of_slack {j : ℕ} (hj : 1 < j) {c : ℤ → ℂ} {G : AddCircle T → ℂ}
    (hG : MemLp G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (hG_nn : HasNonnegFourierCoeff G)
    (hslack : ∀ n : ℤ, ‖c n‖ < (fourierCoeff (conjPowFactor j G) n).re → fourierCoeff G n = 0) :
    ∀ n : ℤ, c n = 0 → fourierCoeff G n = 0 := by
  intro n hcn
  by_contra hGn
  have hre_pos : 0 < (fourierCoeff G n).re :=
    lt_of_le_of_ne (hG_nn n).2 fun heq ↦ hGn (Complex.ext heq.symm (hG_nn n).1)
  have hG_int_nn : 0 ≤ ∫ x, ‖G x‖ ^ (2 * (j - 1)) ∂AddCircle.haarAddCircle :=
    integral_nonneg fun _ ↦ by positivity
  rcases eq_or_lt_of_le hG_int_nn with h0 | hpos
  · have hm : Integrable (fun x : AddCircle T ↦ ‖G x‖ ^ (2 * (j - 1))) AddCircle.haarAddCircle := by
      have h2j_pos : (0 : ℝ) < 2 * (j : ℝ) := by positivity
      have h_int_2j : Integrable (fun x ↦ ‖G x‖ ^ (2 * (j : ℝ))) AddCircle.haarAddCircle := by
        simpa [ENNReal.toReal_ofReal h2j_pos.le] using
          hG.integrable_norm_rpow (ENNReal.ofReal_pos.mpr h2j_pos).ne' ENNReal.ofReal_ne_top
      have hle_exp : ((2 * (j - 1) : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
        linarith
      simpa only [Real.rpow_natCast] using
        integrable_norm_rpow_of_le hG.aestronglyMeasurable (by positivity) h2j_pos.le hle_exp
          h_int_2j
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hm).mp h0.symm
    have hG0 : G =ᵐ[AddCircle.haarAddCircle] 0 := hae0.mono fun x hx ↦ by
      have hexp : 2 * (j - 1) ≠ 0 := by omega
      exact norm_eq_zero.mp ((pow_eq_zero_iff hexp).mp hx)
    have hc0 : fourierCoeff G n = 0 := by
      rw [fourierCoeff_congr_ae hG0]; simp [fourierCoeff]
    exact hGn hc0
  · have hlt : ‖c n‖ < (fourierCoeff (conjPowFactor j G) n).re := by
      rw [hcn, norm_zero]
      exact (mul_pos hre_pos hpos).trans_le (fourierCoeff_conjPowFactor_ge hj hG hG_nn n)
    exact hGn (hslack n hlt)

end TrigPolyConvolutions

end Papers.arxiv_2112_13799
