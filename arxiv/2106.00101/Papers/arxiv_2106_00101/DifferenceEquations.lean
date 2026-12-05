module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachid Bellaama, Benharrat Belaïdi, "Lower
   Bound Estimates of the Order of Meromorphic Solutions to Non-Homogeneous Linear
   Differential-Difference Equations", arXiv:2106.00101, https://arxiv.org/abs/2106.00101.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.Defs
public import Papers.arxiv_2106_00101.Defs

import PaperLib.Analysis.MeromorphicDifference.CharacteristicShift
import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2106_00101.PrelimLemmas

/-!
# Growth of Meromorphic Solutions to Higher-Order Linear Difference Equations

Complete formalization of Theorems A and B from Section 1 of Bellaama and Belaïdi
(`main.tex`, `arXiv:2106.00101v1`) under standard Lean axioms.

Both theorems bound the Nevanlinna order `ValueDistribution.nevanlinnaOrder f` of meromorphic
solutions `f : ℂ → ℂ` to the higher-order linear difference equation
`A_n(z) f(z + c_n) + ⋯ + A_1(z) f(z + c_1) + A_0(z) f(z) = A_{n+1}(z)` (`IsMeroDiffSolution`)
across **all** dominant and secondary coefficient indices `k, l : Fin (n + 2)` (covering both
left-hand indices `0, …, n` and the right-hand forcing index `n + 1` via a unified symmetric
extended shift vector):

1. **Entire-coefficient pure difference equations**:
   `theorem_A_nonhomogeneous`, `theorem_A_homogeneous`, and `theorem_A` establish
   `lowerOrder (A l) ≤ nevanlinnaOrder f` when `A (Fin.last (n + 1)) ≠ 0`, and
   `lowerOrder (A l) + 1 ≤ nevanlinnaOrder f` for codiscretely non-zero solutions when
   `A (Fin.last (n + 1)) = 0`.
2. **Meromorphic-coefficient pure difference equations**:
   `theorem_B_general` establishes the non-homogeneous and homogeneous lower bounds without
   requiring `lowerType (A l) < ⊤`, and `theorem_B_nonhomogeneous`, `theorem_B_homogeneous`, and
   `theorem_B` provide the 1-to-1 statements matching the source hypotheses.

## Main declarations

All declarations live in `namespace Papers.arxiv_2106_00101`:

* `theorem_A_nonhomogeneous`, `theorem_A_homogeneous`, `theorem_A`
* `theorem_B_general`, `theorem_B_nonhomogeneous`, `theorem_B_homogeneous`, `theorem_B`

## Source correspondence

* `main.tex`:
  - Eq. `(1.1)` (lines 97–101) and Theorem A (lines 113–134): `theorem_A_nonhomogeneous`,
    `theorem_A_homogeneous`, `theorem_A`
  - Eq. `(1.1)` (lines 97–101) and Theorem B (lines 138–172): `theorem_B_general`,
    `theorem_B_nonhomogeneous`, `theorem_B_homogeneous`, `theorem_B`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_00101

open Asymptotics Complex Filter MeasureTheory Metric Real Set Topology ValueDistribution
open scoped ENNReal NNReal

/-! ### Unified Extended Shift Vector and Asymptotic Helpers -/

private noncomputable def diffBasisVec {n : ℕ} (c : Fin n → ℂ) (f : ℂ → ℂ) :
    Fin (n + 2) → ℂ → ℂ :=
  Fin.lastCases (fun _ ↦ (-1 : ℂ)) (fun i z ↦ f (z + extendShiftsZero c i))

@[simp]
private lemma diffBasisVec_last {n : ℕ} (c : Fin n → ℂ) (f : ℂ → ℂ) (z : ℂ) :
    diffBasisVec c f (Fin.last (n + 1)) z = -1 := by
  simp [diffBasisVec]

@[simp]
private lemma diffBasisVec_castSucc {n : ℕ} (c : Fin n → ℂ) (f : ℂ → ℂ)
    (i : Fin (n + 1)) (z : ℂ) :
    diffBasisVec c f i.castSucc z = f (z + extendShiftsZero c i) := by
  simp [diffBasisVec]

private lemma sum_mul_diffBasisVec_eq_sub {n : ℕ} (A : Fin (n + 2) → ℂ → ℂ)
    (c : Fin n → ℂ) (f : ℂ → ℂ) (z : ℂ) :
    (∑ j : Fin (n + 2), A j z * diffBasisVec c f j z) =
      linDiffEval n (fun i ↦ A i.castSucc) c f z - A (Fin.last (n + 1)) z := by
  rw [Fin.sum_univ_castSucc]
  simp only [diffBasisVec_castSucc, diffBasisVec_last, mul_neg, mul_one, ← sub_eq_add_neg]
  congr 1
  rw [Fin.sum_univ_succ, linDiffEval_apply]
  simp

private lemma meromorphic_diffBasisVec {n : ℕ} (c : Fin n → ℂ) {f : ℂ → ℂ}
    (hf : Meromorphic f) (j : Fin (n + 2)) :
    Meromorphic (diffBasisVec c f j) := by
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
  · have heq : diffBasisVec c f i.castSucc = fun z ↦ f (z + extendShiftsZero c i) :=
      funext (diffBasisVec_castSucc c f i)
    rw [heq]
    exact Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
  · have heq : diffBasisVec c f (Fin.last (n + 1)) = fun _ ↦ (-1 : ℂ) :=
      funext (diffBasisVec_last c f)
    rw [heq]
    exact Meromorphic.const (-1 : ℂ)

private lemma eventually_codiscrete_diffBasisVec_ne_zero {n : ℕ} (c : Fin n → ℂ) {f : ℂ → ℂ}
    (hf : Meromorphic f) (hne : ¬ (f =ᶠ[codiscrete ℂ] 0)) (j : Fin (n + 2)) :
    ∀ᶠ z in codiscrete ℂ, diffBasisVec c f j z ≠ 0 := by
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
  · simpa only [diffBasisVec_castSucc] using
      eventually_codiscrete_comp_add (extendShiftsZero c i)
        (eventually_codiscrete_ne_zero_of_not_eventuallyEq_zero hf hne)
  · exact Filter.Eventually.of_forall fun _ ↦ by simp

private lemma not_eventuallyEq_zero_of_isMeroDiffSolution {n : ℕ}
    {A : Fin (n + 2) → ℂ → ℂ} {c : Fin n → ℂ} {f : ℂ → ℂ}
    (hsol : IsMeroDiffSolution n A c f)
    (hnh : ¬ (A (Fin.last (n + 1)) =ᶠ[codiscrete ℂ] 0)) :
    ¬ (f =ᶠ[codiscrete ℂ] 0) := by
  intro hf0
  apply hnh
  have heval0 : linDiffEval n (fun i ↦ A i.castSucc) c (0 : ℂ → ℂ) = 0 :=
    funext (linDiffEval_zero n (fun i ↦ A i.castSucc) c)
  exact hsol.eventuallyEq.symm.trans
    ((linDiffEval_congr_codiscrete (fun i ↦ A i.castSucc) c hf0).trans
      (Filter.EventuallyEq.of_eq heval0))

private lemma not_eventuallyEq_codiscrete_zero_of_continuous_ne_zero {g : ℂ → ℂ}
    (hg : Continuous g) (hne : g ≠ 0) :
    ¬ (g =ᶠ[codiscrete ℂ] 0) := by
  intro hg0
  apply hne
  ext z
  have h1 : Tendsto g (𝓝[≠] z) (𝓝 (g z)) :=
    hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h0z : g =ᶠ[𝓝[≠] z] 0 := mem_codiscrete_iff_forall_mem_nhdsNE.mp hg0 z
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' h0z.symm)

private lemma eventuallyEq_codiscrete_neg_coeff_all {n : ℕ}
    {A : Fin (n + 2) → ℂ → ℂ} {c : Fin n → ℂ} {f : ℂ → ℂ}
    (hsol : IsMeroDiffSolution n A c f) (hne : ¬ (f =ᶠ[codiscrete ℂ] 0))
    (l : Fin (n + 2)) :
    (fun z ↦ -A l z) =ᶠ[codiscrete ℂ] fun z ↦
      ∑ j ∈ Finset.univ.erase l,
        A j z * (diffBasisVec c f j z / diffBasisVec c f l z) := by
  filter_upwards [hsol.eventuallyEq,
    eventually_codiscrete_diffBasisVec_ne_zero c hsol.meromorphic hne l] with z hz hzl
  have hsum : ∑ j : Fin (n + 2), A j z * diffBasisVec c f j z = 0 := by
    rw [sum_mul_diffBasisVec_eq_sub, hz, sub_self]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hsum
  have hterm : ∀ j ∈ Finset.univ.erase l,
      A j z * (diffBasisVec c f j z / diffBasisVec c f l z) =
        A j z * diffBasisVec c f j z / diffBasisVec c f l z :=
    fun _ _ ↦ mul_div_assoc' _ _ _
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, eq_div_iff hzl]
  linear_combination -hsum

private lemma hasFiniteLogMeasure_biUnion {ι : Type*} (s : Finset ι) {E : ι → Set ℝ}
    (hE : ∀ i ∈ s, HasFiniteLogMeasure (E i)) :
    HasFiniteLogMeasure (⋃ i ∈ s, E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hE a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hE i (Finset.mem_insert_of_mem hi))

private lemma maxMod_le_of_codiscrete_sphere {g : ℂ → ℂ} (hg : Continuous g)
    {r M : ℝ} (hr : 0 < r) (h : ∀ᶠ z in codiscrete ℂ, ‖z‖ = r → ‖g z‖ ≤ M) :
    maxMod g r ≤ M := by
  obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := exists_mem_sphere_norm_eq_maxMod hg hr.le
  have hz₀_norm : ‖z₀‖ = r := by simpa [mem_sphere_zero_iff_norm] using hz₀_mem
  have hz₀_ne : z₀ ≠ 0 := by
    intro h0; subst h0; simp only [norm_zero] at hz₀_norm; linarith
  have hnhds : ∀ᶠ z in 𝓝[≠] z₀, ‖z‖ = r → ‖g z‖ ≤ M :=
    mem_codiscrete_iff_forall_mem_nhdsNE.mp h z₀
  let γ : ℝ → ℂ := fun t ↦ z₀ * Complex.exp ((t : ℂ) * Complex.I)
  have hγ_cont : Continuous γ := by fun_prop
  have hγ0 : γ 0 = z₀ := by simp [γ]
  have hγ_norm : ∀ t : ℝ, ‖γ t‖ = r := fun t ↦ by
    simp [γ, Complex.norm_exp_ofReal_mul_I, hz₀_norm]
  have hγ_tendsto : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[≠] z₀) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [hγ0] using (hγ_cont.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht h_eq
    have hexp_one : Complex.exp ((t : ℂ) * Complex.I) = 1 :=
      (mul_right_eq_self₀.mp h_eq).resolve_right hz₀_ne
    have him := congr_arg Complex.im hexp_one
    rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    linarith [Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2]
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖g (γ t)‖ ≤ M :=
    (hγ_tendsto.eventually hnhds).mono fun t ht ↦ ht (hγ_norm t)
  have hlim : Tendsto (fun t : ℝ ↦ ‖g (γ t)‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖g z₀‖) := by
    simpa [hγ0] using ((hg.comp hγ_cont).norm.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [← hz₀_eq]
  exact le_of_tendsto hlim hle

private lemma eventually_rpow_le_const_mul_rpow {σ μ c : ℝ} (hσ : σ < μ) (hc : 0 < c) :
    ∀ᶠ r : ℝ in atTop, r ^ σ ≤ c * r ^ μ := by
  have hlim : Tendsto (fun r : ℝ ↦ r ^ (σ - μ)) atTop (𝓝 0) := by
    rw [show σ - μ = -(μ - σ) by ring]
    exact tendsto_rpow_neg_atTop (sub_pos.mpr hσ)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually (Iio_mem_nhds hc)] with r hr hlt
  have hrp : 0 < r ^ μ := Real.rpow_pos_of_pos hr μ
  exact ((div_lt_iff₀ hrp).mp (by rwa [← Real.rpow_sub hr])).le

private lemma le_of_frequently_mul_rpow_le {δ μ K B C α β : ℝ}
    (hδ : 0 < δ) (hμ : 0 < μ) (hβ : β < μ)
    (hfreq : ∃ᶠ r : ℝ in atTop, δ * r ^ μ ≤ K + B * r ^ β + C * r ^ α) :
    μ ≤ α := by
  by_contra! hα
  have hlim1 : Tendsto (fun r : ℝ ↦ K * r ^ (-μ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hμ).const_mul K
  have hlim2 : Tendsto (fun r : ℝ ↦ B * r ^ (β - μ)) atTop (𝓝 0) := by
    rw [show β - μ = -(μ - β) by ring]
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hβ)).const_mul B
  have hlim3 : Tendsto (fun r : ℝ ↦ C * r ^ (α - μ)) atTop (𝓝 0) := by
    rw [show α - μ = -(μ - α) by ring]
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hα)).const_mul C
  have hlim : Tendsto
      (fun r : ℝ ↦ K * r ^ (-μ) + B * r ^ (β - μ) + C * r ^ (α - μ)) atTop (𝓝 0) := by
    simpa using (hlim1.add hlim2).add hlim3
  have hev : ∀ᶠ r : ℝ in atTop, K + B * r ^ β + C * r ^ α < δ * r ^ μ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually (Iio_mem_nhds hδ)] with r hr hlt
    have hrp : 0 < r ^ μ := Real.rpow_pos_of_pos hr μ
    have hdiv : (K + B * r ^ β + C * r ^ α) / r ^ μ =
        K * r ^ (-μ) + B * r ^ (β - μ) + C * r ^ (α - μ) := by
      rw [add_div, add_div, div_eq_mul_inv K, ← Real.rpow_neg hr.le,
        mul_div_assoc B, ← Real.rpow_sub hr, mul_div_assoc C, ← Real.rpow_sub hr]
    exact (div_lt_iff₀ hrp).mp (hdiv ▸ hlt)
  obtain ⟨r, hge, hlt⟩ := (hfreq.and_eventually hev).exists
  linarith

private lemma characteristic_eq_add_top (g : ℂ → ℂ) (r : ℝ) :
    characteristic g ⊤ r = proximity g ⊤ r + logCounting g ⊤ r := rfl

/-! ### Section 1: Pure Linear Difference Equations with Entire Coefficients (Theorem A) -/

private lemma exists_hasFiniteLogMeasure_maxMod_le_entire {n : ℕ}
    {A : Fin (n + 2) → ℂ → ℂ} {c : Fin n → ℂ} {f : ℂ → ℂ} {l : Fin (n + 2)}
    (hc0 : ∀ i, c i ≠ 0) (hc : Function.Injective c)
    (hA : ∀ j, Differentiable ℂ (A j))
    (h1_pos : 0 < lowerOrder (A l))
    (hsol : IsMeroDiffSolution n A c f) (hfin_f : nevanlinnaOrder f < ⊤)
    (hom : Bool)
    (hhom : if hom then A (Fin.last (n + 1)) = 0 ∧ ¬ (f =ᶠ[codiscrete ℂ] 0)
      else A (Fin.last (n + 1)) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E_bad : Set ℝ, HasFiniteLogMeasure E_bad ∧
      ∀ r : ℝ, 1 < r → r ∉ E_bad →
        maxMod (A l) r ≤
          (∑ j ∈ Finset.univ.erase l, maxMod (A j) r) *
            Real.exp (r ^ ((nevanlinnaOrder f).toReal - (if hom then 1 else 0) + ε)) := by
  have hc_inj : Function.Injective (extendShiftsZero c) := injective_extendShiftsZero hc0 hc
  have hf : Meromorphic f := hsol.meromorphic
  have hne : ¬ (f =ᶠ[codiscrete ℂ] 0) := by
    cases hom
    · exact not_eventuallyEq_zero_of_isMeroDiffSolution hsol
        (not_eventuallyEq_codiscrete_zero_of_continuous_ne_zero
          (hA (Fin.last (n + 1))).continuous hhom)
    · exact hhom.2
  let E₂ : Fin (n + 1) → Fin (n + 1) → Set ℝ := fun i₁ i₂ ↦
    if h : i₂ ≠ i₁ then Classical.choose (lemma_2_2 hf hne hfin_f (hc_inj.ne h) hε) else ∅
  have hE₂_fin : ∀ i₁ i₂, HasFiniteLogMeasure (E₂ i₁ i₂) := fun i₁ i₂ ↦ by
    dsimp only [E₂]
    split_ifs with h
    · exact (Classical.choose_spec (lemma_2_2 hf hne hfin_f (hc_inj.ne h) hε)).2.2.1
    · exact hasFiniteLogMeasure_empty
  have hE₂_bd : ∀ {i₁ i₂ : Fin (n + 1)} (h : i₂ ≠ i₁) {z : ℂ},
      1 < ‖z‖ → ‖z‖ ∉ E₂ i₁ i₂ →
        ‖f (z + extendShiftsZero c i₂) / f (z + extendShiftsZero c i₁)‖ ≤
          Real.exp (‖z‖ ^ ((nevanlinnaOrder f).toReal - 1 + ε)) := by
    intro i₁ i₂ h z hz1 hzE
    have hspec := (Classical.choose_spec (lemma_2_2 hf hne hfin_f (hc_inj.ne h) hε)).2.2.2 z
    have hnot :
        ‖z‖ ∉ Set.Icc 0 1 ∪ Classical.choose (lemma_2_2 hf hne hfin_f (hc_inj.ne h) hε) := by
      rintro (⟨_, hle1⟩ | hmem)
      · linarith
      · exact hzE (by simpa [E₂, h] using hmem)
    exact (hspec hnot).2
  let g : Fin (n + 1) → ℂ → ℂ := fun i z ↦ f (z + extendShiftsZero c i)
  have hg_mero : ∀ i, Meromorphic (g i) := fun i ↦
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
  have hg_ne : ∀ i, ¬ (g i =ᶠ[codiscrete ℂ] 0) := fun i hgi ↦ hne <|
    (eventually_codiscrete_comp_add (-extendShiftsZero c i) hgi).mono fun z hz ↦ by
      simpa [g, add_sub_cancel_right] using hz
  have hg_ord : ∀ i, nevanlinnaOrder (g i) = nevanlinnaOrder f := fun i ↦
    lemma_2_3_nevanlinnaOrder hf (extendShiftsZero c i)
  let E₃ : Fin (n + 1) → Set ℝ := fun i ↦
    Classical.choose (lemma_2_4 (hg_mero i) (hg_ne i) (hg_ord i ▸ hfin_f) hε)
  have hE₃_fin : ∀ i, HasFiniteLogMeasure (E₃ i) := fun i ↦
    (Classical.choose_spec (lemma_2_4 (hg_mero i) (hg_ne i) (hg_ord i ▸ hfin_f) hε)).2.2.2.1
  have hE₃_bd : ∀ (i : Fin (n + 1)) {z : ℂ}, 1 < ‖z‖ → ‖z‖ ∉ E₃ i →
      Real.exp (-‖z‖ ^ ((nevanlinnaOrder f).toReal + ε)) ≤ ‖g i z‖ ∧
        ‖g i z‖ ≤ Real.exp (‖z‖ ^ ((nevanlinnaOrder f).toReal + ε)) := by
    intro i z hz1 hzE
    have hspec :=
      (Classical.choose_spec (lemma_2_4 (hg_mero i) (hg_ne i) (hg_ord i ▸ hfin_f) hε)).2.2.2.2 z
    have hnot : ‖z‖ ∉ Set.Icc 0 1 ∪
        Classical.choose (lemma_2_4 (hg_mero i) (hg_ne i) (hg_ord i ▸ hfin_f) hε) := by
      rintro (⟨_, hle1⟩ | hmem)
      · linarith
      · exact hzE hmem
    simpa [hg_ord i] using hspec hnot
  let E_bad : Set ℝ :=
    (⋃ i₁ ∈ (Finset.univ : Finset (Fin (n + 1))),
      ⋃ i₂ ∈ (Finset.univ : Finset (Fin (n + 1))), E₂ i₁ i₂) ∪
    (⋃ i ∈ (Finset.univ : Finset (Fin (n + 1))), E₃ i)
  have hE_bad_fin : HasFiniteLogMeasure E_bad :=
    (hasFiniteLogMeasure_biUnion Finset.univ fun i₁ _ ↦
      hasFiniteLogMeasure_biUnion Finset.univ fun i₂ _ ↦ hE₂_fin i₁ i₂).union
      (hasFiniteLogMeasure_biUnion Finset.univ fun i _ ↦ hE₃_fin i)
  refine ⟨E_bad, hE_bad_fin, fun r hr1 hrE ↦ ?_⟩
  refine maxMod_le_of_codiscrete_sphere (hA l).continuous (zero_lt_one.trans hr1) ?_
  filter_upwards [eventuallyEq_codiscrete_neg_coeff_all hsol hne l] with z hz_iso hz_norm
  have hnorm_eq : ‖A l z‖ =
      ‖∑ j ∈ Finset.univ.erase l, A j z * (diffBasisVec c f j z / diffBasisVec c f l z)‖ := by
    rw [← norm_neg (A l z), hz_iso]
  rw [hnorm_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hjl : j ≠ l := (Finset.mem_erase.mp hj).1
  rw [norm_mul]
  have hAj_le : ‖A j z‖ ≤ maxMod (A j) r := norm_le_maxMod_of_norm_le (hA j) hz_norm.le
  have hz1 : 1 < ‖z‖ := hz_norm ▸ hr1
  have not_mem_E₂ : ∀ i₁ i₂, ‖z‖ ∉ E₂ i₁ i₂ := fun i₁ i₂ hmem ↦
    hrE (Or.inl <| Set.mem_biUnion (Finset.mem_univ i₁) <|
      Set.mem_biUnion (Finset.mem_univ i₂) (hz_norm ▸ hmem))
  have not_mem_E₃ : ∀ i, ‖z‖ ∉ E₃ i := fun i hmem ↦
    hrE (Or.inr <| Set.mem_biUnion (Finset.mem_univ i) (hz_norm ▸ hmem))
  cases hom
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    refine mul_le_mul hAj_le ?_ (norm_nonneg _) (maxMod_nonneg (A j) r)
    rcases Fin.eq_castSucc_or_eq_last l with ⟨i₁, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨i₂, rfl⟩ | rfl
      · have hi₂₁ : i₂ ≠ i₁ := fun heq ↦ hjl (by rw [heq])
        have hstep := hE₂_bd hi₂₁ hz1 (not_mem_E₂ i₁ i₂)
        simp only [diffBasisVec_castSucc, hz_norm] at hstep ⊢
        exact hstep.trans (Real.exp_le_exp.mpr <|
          Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith))
      · have hlo := (hE₃_bd i₁ hz1 (not_mem_E₃ i₁)).1
        simp only [diffBasisVec_last, diffBasisVec_castSucc, g, hz_norm] at hlo ⊢
        rw [norm_div, norm_neg, norm_one, one_div]
        exact (inv_anti₀ (Real.exp_pos _) hlo).trans_eq (by rw [Real.exp_neg, inv_inv])
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨i₂, rfl⟩ | rfl
      · have hhi := (hE₃_bd i₂ hz1 (not_mem_E₃ i₂)).2
        simpa only [diffBasisVec_castSucc, diffBasisVec_last, div_neg, div_one, norm_neg,
          g, hz_norm] using hhi
      · exact absurd rfl hjl
  · simp only [↓reduceIte]
    have hAlast0 : A (Fin.last (n + 1)) = 0 := hhom.1
    rcases Fin.eq_castSucc_or_eq_last l with ⟨i₁, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨i₂, rfl⟩ | rfl
      · have hi₂₁ : i₂ ≠ i₁ := fun heq ↦ hjl (by rw [heq])
        have hstep := hE₂_bd hi₂₁ hz1 (not_mem_E₂ i₁ i₂)
        simp only [diffBasisVec_castSucc, hz_norm] at hstep ⊢
        exact mul_le_mul hAj_le hstep (norm_nonneg _) (maxMod_nonneg _ r)
      · rw [congr_fun hAlast0 z, Pi.zero_apply, norm_zero, zero_mul]
        exact mul_nonneg (maxMod_nonneg _ r) (Real.exp_pos _).le
    · exfalso
      exact h1_pos.ne' (by rw [hAlast0]; exact lowerOrder_const 0)

private lemma eventually_maxMod_le_exp_const_mul_of_lt {g : ℂ → ℂ} {μ_enn : ℝ≥0∞} {c_lo : ℝ}
    (hg : Differentiable ℂ g) (hfin : μ_enn < ⊤) (hlt : nevanlinnaOrder g < μ_enn)
    (hc_lo : 0 < c_lo) :
    ∀ᶠ r : ℝ in atTop, maxMod g r ≤ Real.exp (c_lo * r ^ μ_enn.toReal) := by
  have hg_fin : nevanlinnaOrder g < ⊤ := hlt.trans hfin
  have hg_mfin : maxModOrder g < ⊤ := by rwa [maxModOrder_eq_nevanlinnaOrder hg]
  have htoReal : (maxModOrder g).toReal < μ_enn.toReal := by
    rw [maxModOrder_eq_nevanlinnaOrder hg]
    exact (ENNReal.toReal_lt_toReal hg_fin.ne hfin.ne).mpr hlt
  set ε_g : ℝ := (μ_enn.toReal - (maxModOrder g).toReal) / 2
  have hε_g : 0 < ε_g := by dsimp [ε_g]; linarith
  have hexp_lt : (maxModOrder g).toReal + ε_g < μ_enn.toReal := by dsimp [ε_g]; linarith
  filter_upwards [eventually_maxMod_le_exp_rpow hg_mfin hε_g,
    eventually_rpow_le_const_mul_rpow hexp_lt hc_lo] with r hbd hdom
  exact hbd.trans (Real.exp_le_exp.mpr hdom)

private lemma theorem_A_order_le {n : ℕ}
    {A : Fin (n + 2) → ℂ → ℂ} {c : Fin n → ℂ} {f : ℂ → ℂ} {k l : Fin (n + 2)}
    (hc0 : ∀ i, c i ≠ 0) (hc : Function.Injective c)
    (hA : ∀ j, Differentiable ℂ (A j))
    (h1_pos : 0 < lowerOrder (A l)) (h1_fin : lowerOrder (A l) < ⊤)
    (h1_k : lowerOrder (A k) ≤ lowerOrder (A l))
    (h1_j : ∀ j, j ≠ k → j ≠ l → nevanlinnaOrder (A j) ≤ lowerOrder (A l))
    (h2 : lowerOrder (A l) = lowerOrder (A k) → maxModLowerType (A k) < maxModLowerType (A l))
    (h3 : ∀ j, j ≠ k → j ≠ l → nevanlinnaOrder (A j) = lowerOrder (A l) →
      maxModType (A j) < maxModLowerType (A l))
    (hsol : IsMeroDiffSolution n A c f) (hfin_f : nevanlinnaOrder f < ⊤)
    (hom : Bool)
    (hhom : if hom then A (Fin.last (n + 1)) = 0 ∧ ¬ (f =ᶠ[codiscrete ℂ] 0)
      else A (Fin.last (n + 1)) ≠ 0) :
    (lowerOrder (A l)).toReal ≤ (nevanlinnaOrder f).toReal - (if hom then 1 else 0) := by
  classical
  set μ : ℝ := (lowerOrder (A l)).toReal
  set ρ_f : ℝ := (nevanlinnaOrder f).toReal
  set d : ℝ := if hom then 1 else 0
  have hμ_pos : 0 < μ := ENNReal.toReal_pos h1_pos.ne' h1_fin.ne
  have hkl : k ≠ l := by rintro rfl; exact lt_irrefl _ (h2 rfl)
  let S : Finset (Fin (n + 2)) := Finset.univ.erase l
  have hS_card : (0 : ℝ) < (S.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨k, Finset.mem_erase.mpr ⟨hkl, Finset.mem_univ k⟩⟩)
  let J_eq : Finset (Fin (n + 2)) :=
    Finset.univ.filter fun j ↦ j ≠ k ∧ j ≠ l ∧ nevanlinnaOrder (A j) = lowerOrder (A l)
  have hsub_ord : ∀ j ∈ S, j ≠ k → j ∉ J_eq → nevanlinnaOrder (A j) < lowerOrder (A l) := by
    intro j hj hjk hjJ
    have hjl : j ≠ l := (Finset.mem_erase.mp hj).1
    exact lt_of_le_of_ne (h1_j j hjk hjl) fun heq ↦
      hjJ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk, hjl, heq⟩)
  by_contra! hlt_goal
  set gap : ℝ := (μ - (ρ_f - d)) / 4
  have hgap_pos : 0 < gap := by dsimp [gap]; linarith
  -- Common deduction for Cases (ii), (iii), and (iv) once a dominant RHS type
  -- τ_rhs < τ̲_M(A_l) is identified.
  have htype_contradiction : ∀ (τ_rhs : ℝ≥0∞), τ_rhs < maxModLowerType (A l) →
      (∀ j ∈ J_eq, maxModType (A j) ≤ τ_rhs) →
      (∀ {c_lo ε_type : ℝ}, 0 < c_lo → 0 < ε_type → τ_rhs.toReal + ε_type ≤ c_lo →
        ∃ E_inf : Set ℝ, E_inf ⊆ Set.Ioi 1 ∧ ¬ HasFiniteLogMeasure E_inf ∧
          ∀ᶠ r : ℝ in atTop, r ∈ E_inf → maxMod (A k) r ≤ Real.exp (c_lo * r ^ μ)) →
      False := by
    intro τ_rhs hτ_lt hJ_le hex_k
    obtain ⟨q, hq_gt, hq_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hτ_lt
    have hτ_fin : τ_rhs < ⊤ := hq_gt.trans_le le_top
    have hτ_toReal_lt : τ_rhs.toReal < (q : ℝ) :=
      (ENNReal.toReal_lt_toReal hτ_fin.ne ENNReal.coe_ne_top).mpr hq_gt
    have hq_pos : 0 < (q : ℝ) := ENNReal.toReal_nonneg.trans_lt hτ_toReal_lt
    set c_lo : ℝ := (τ_rhs.toReal + (q : ℝ)) / 2
    set ε_type : ℝ := ((q : ℝ) - τ_rhs.toReal) / 2
    have hc_lo_pos : 0 < c_lo := by dsimp [c_lo]; linarith [ENNReal.toReal_nonneg (a := τ_rhs)]
    have hε_type_pos : 0 < ε_type := by dsimp [ε_type]; linarith
    obtain ⟨E_inf, hE_sub, hE_inf, hAk_ev⟩ :=
      hex_k hc_lo_pos hε_type_pos (by dsimp [c_lo, ε_type]; linarith)
    obtain ⟨E_bad, hE_bad_fin, hE_bad_bd⟩ :=
      exists_hasFiniteLogMeasure_maxMod_le_entire hc0 hc hA h1_pos hsol hfin_f hom hhom hgap_pos
    have hAl_ev : ∀ᶠ r : ℝ in atTop, Real.exp ((q : ℝ) * r ^ μ) ≤ maxMod (A l) r := by
      have hq_ofReal : ENNReal.ofReal (q : ℝ) < maxModLowerType (A l) := by
        rwa [ENNReal.ofReal_coe_nnreal]
      simpa [maxModLowerOrder_eq_lowerOrder (hA l), μ] using
        eventually_exp_mul_le_maxMod_of_lt_lowerType hq_pos hq_ofReal
    have hS_ev : ∀ᶠ r : ℝ in atTop, ∀ j ∈ S, j ≠ k →
        maxMod (A j) r ≤ Real.exp (c_lo * r ^ μ) := by
      refine eventually_all.mpr fun j ↦ ?_
      by_cases hjS : j ∈ S
      · by_cases hjk : j = k
        · exact Filter.Eventually.of_forall fun _ _ h ↦ absurd hjk h
        · by_cases hjJ : j ∈ J_eq
          · have hτj_le := hJ_le j hjJ
            have hτj_fin : maxModType (A j) < ⊤ := hτj_le.trans_lt hτ_fin
            have hτj_toReal : (maxModType (A j)).toReal ≤ τ_rhs.toReal :=
              ENNReal.toReal_mono hτ_fin.ne hτj_le
            have hj_ord : maxModOrder (A j) = lowerOrder (A l) := by
              rw [maxModOrder_eq_nevanlinnaOrder (hA j)]
              exact (Finset.mem_filter.mp hjJ).2.2.2
            filter_upwards [eventually_gt_atTop (0 : ℝ),
              eventually_maxMod_le_exp_type_mul (f := A j) (hj_ord ▸ h1_pos) (hj_ord ▸ h1_fin)
                hτj_fin hε_type_pos] with r hr hbd _ _
            rw [hj_ord] at hbd
            have hcoef : (maxModType (A j)).toReal + ε_type ≤ c_lo := by
              dsimp [c_lo, ε_type]; linarith
            exact hbd.trans (Real.exp_le_exp.mpr <|
              mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hr.le μ))
          · exact (eventually_maxMod_le_exp_const_mul_of_lt (hA j) h1_fin
              (hsub_ord j hjS hjk hjJ) hc_lo_pos).mono fun _ h _ _ ↦ h
      · exact Filter.Eventually.of_forall fun _ h _ ↦ absurd h hjS
    have hfreq :=
      (frequently_notMem_atTop_of_not_hasFiniteLogMeasure hE_inf hE_bad_fin).and_eventually
        (hAl_ev.and (hAk_ev.and hS_ev))
    have hfreq_rpow : ∃ᶠ r : ℝ in atTop,
        ((q : ℝ) - c_lo) * r ^ μ ≤
          Real.log (S.card : ℝ) + 0 * r ^ (0 : ℝ) + 1 * r ^ (ρ_f - d + gap) := by
      refine hfreq.mono fun r ⟨⟨hrE, hrEbad⟩, hAl_r, hAk_r, hS_r⟩ ↦ ?_
      have hr1 : 1 < r := hE_sub hrE
      have hsum_le : ∑ j ∈ S, maxMod (A j) r ≤ (S.card : ℝ) * Real.exp (c_lo * r ^ μ) := by
        rw [← nsmul_eq_mul]
        refine Finset.sum_le_card_nsmul S _ _ fun j hj ↦ ?_
        by_cases hjk : j = k
        · subst hjk; exact hAk_r hrE
        · exact hS_r j hj hjk
      have hmain := hAl_r.trans ((hE_bad_bd r hr1 hrEbad).trans
        (mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le))
      have hrhs_eq : (S.card : ℝ) * Real.exp (c_lo * r ^ μ) * Real.exp (r ^ (ρ_f - d + gap)) =
          Real.exp (Real.log (S.card : ℝ) + c_lo * r ^ μ + r ^ (ρ_f - d + gap)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hS_card]
      rw [hrhs_eq, Real.exp_le_exp] at hmain
      linarith
    have hδ_pos : 0 < (q : ℝ) - c_lo := by dsimp [c_lo]; linarith
    have hres := le_of_frequently_mul_rpow_le hδ_pos hμ_pos hμ_pos hfreq_rpow
    dsimp [gap] at hres; linarith
  rcases lt_or_eq_of_le h1_k with hk_lt | hk_eq
  · by_cases hJ : J_eq.Nonempty
    · -- Case (iii): lowerOrder (A k) < lowerOrder (A l) and J_eq.Nonempty
      obtain ⟨j₀, hj₀⟩ := hJ
      obtain ⟨hj₀k, hj₀l, hj₀_ord⟩ := (Finset.mem_filter.mp hj₀).2
      have hτ_pos : 0 < maxModLowerType (A l) :=
        zero_le.trans_lt (h3 j₀ hj₀k hj₀l hj₀_ord)
      have hsup_lt : (J_eq.sup fun j ↦ maxModType (A j)) < maxModLowerType (A l) := by
        rw [Finset.sup_lt_iff hτ_pos]
        intro j hj
        obtain ⟨hjk, hjl, hj_ord⟩ := (Finset.mem_filter.mp hj).2
        exact h3 j hjk hjl hj_ord
      refine htype_contradiction (J_eq.sup fun j ↦ maxModType (A j)) hsup_lt
        (fun j hj ↦ Finset.le_sup (f := fun i ↦ maxModType (A i)) hj)
        fun {c_lo _} hc_lo_pos _ _ ↦ ?_
      have hk_fin : lowerOrder (A k) < ⊤ := hk_lt.trans h1_fin
      have hk_toReal : (lowerOrder (A k)).toReal < μ :=
        (ENNReal.toReal_lt_toReal hk_fin.ne h1_fin.ne).mpr hk_lt
      set ε_k : ℝ := (μ - (lowerOrder (A k)).toReal) / 2
      have hε_k : 0 < ε_k := by dsimp [ε_k]; linarith
      obtain ⟨E₄, hE₄_sub, hE₄_inf, _, hE₄_bd⟩ := lemma_2_5 (hA k) hk_fin hε_k
      refine ⟨E₄, hE₄_sub, hE₄_inf, ?_⟩
      have hexp_lt : (lowerOrder (A k)).toReal + ε_k < μ := by dsimp [ε_k]; linarith
      filter_upwards [eventually_rpow_le_const_mul_rpow hexp_lt hc_lo_pos] with r hdom hrE₄
      exact (hE₄_bd r hrE₄).le.trans (Real.exp_le_exp.mpr hdom)
    · -- Case (i): lowerOrder (A k) < lowerOrder (A l) and J_eq = ∅
      have hJ_empty : J_eq = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
      let supJ : ℝ≥0∞ := (S.erase k).sup fun j ↦ nevanlinnaOrder (A j)
      have hsupJ_lt : supJ < lowerOrder (A l) := by
        rw [Finset.sup_lt_iff h1_pos]
        intro j hj
        obtain ⟨hjk, hjS⟩ := Finset.mem_erase.mp hj
        exact hsub_ord j hjS hjk (by simp [hJ_empty])
      have hmax_lt : max (lowerOrder (A k)) supJ < lowerOrder (A l) := max_lt hk_lt hsupJ_lt
      have hmax_fin : max (lowerOrder (A k)) supJ < ⊤ := hmax_lt.trans h1_fin
      set ρ_sub : ℝ := (max (lowerOrder (A k)) supJ).toReal
      have hρ_sub_lt : ρ_sub < μ :=
        (ENNReal.toReal_lt_toReal hmax_fin.ne h1_fin.ne).mpr hmax_lt
      set ε_ord : ℝ := min gap ((μ - ρ_sub) / 3)
      have hε_ord_pos : 0 < ε_ord := lt_min hgap_pos (by linarith)
      have hε_ord_le_gap : ε_ord ≤ gap := min_le_left _ _
      have hε_ord_lt : 3 * ε_ord ≤ μ - ρ_sub := by
        linarith [show ε_ord ≤ (μ - ρ_sub) / 3 from min_le_right _ _]
      obtain ⟨E_bad, hE_bad_fin, hE_bad_bd⟩ :=
        exists_hasFiniteLogMeasure_maxMod_le_entire hc0 hc hA h1_pos hsol hfin_f hom hhom
          hε_ord_pos
      obtain ⟨E₄, hE₄_sub, hE₄_inf, _, hE₄_bd⟩ := lemma_2_5 (hA k) (hk_lt.trans h1_fin) hε_ord_pos
      have hm_pos : 0 < maxModLowerOrder (A l) := by rwa [maxModLowerOrder_eq_lowerOrder (hA l)]
      have hm_fin : maxModLowerOrder (A l) < ⊤ := by rwa [maxModLowerOrder_eq_lowerOrder (hA l)]
      have hAl_ev : ∀ᶠ r : ℝ in atTop, Real.exp (r ^ (μ - ε_ord)) ≤ maxMod (A l) r := by
        simpa [maxModLowerOrder_eq_lowerOrder (hA l), μ] using
          eventually_exp_rpow_le_maxMod hm_pos hm_fin hε_ord_pos
      have hS_ev : ∀ᶠ r : ℝ in atTop, ∀ j ∈ S, j ≠ k →
          maxMod (A j) r ≤ Real.exp (r ^ (ρ_sub + ε_ord)) := by
        refine eventually_all.mpr fun j ↦ ?_
        by_cases hjS : j ∈ S
        · by_cases hjk : j = k
          · exact Filter.Eventually.of_forall fun _ _ h ↦ absurd hjk h
          · have hj_le : nevanlinnaOrder (A j) ≤ max (lowerOrder (A k)) supJ :=
              (Finset.le_sup (f := fun i ↦ nevanlinnaOrder (A i))
                (Finset.mem_erase.mpr ⟨hjk, hjS⟩)).trans (le_max_right _ _)
            have hj_fin : maxModOrder (A j) < ⊤ := by
              rw [maxModOrder_eq_nevanlinnaOrder (hA j)]; exact hj_le.trans_lt hmax_fin
            have hj_toReal : (maxModOrder (A j)).toReal ≤ ρ_sub := by
              rw [maxModOrder_eq_nevanlinnaOrder (hA j)]
              exact ENNReal.toReal_mono hmax_fin.ne hj_le
            filter_upwards [eventually_ge_atTop (1 : ℝ),
              eventually_maxMod_le_exp_rpow (f := A j) hj_fin hε_ord_pos] with r hr1 hbd _ _
            exact hbd.trans (Real.exp_le_exp.mpr <|
              Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
        · exact Filter.Eventually.of_forall fun _ h _ ↦ absurd h hjS
      have hk_toReal_le : (lowerOrder (A k)).toReal ≤ ρ_sub :=
        ENNReal.toReal_mono hmax_fin.ne (le_max_left _ _)
      have hfreq :=
        (frequently_notMem_atTop_of_not_hasFiniteLogMeasure hE₄_inf hE_bad_fin).and_eventually
          (hAl_ev.and hS_ev)
      have hfreq_rpow : ∃ᶠ r : ℝ in atTop,
          1 * r ^ (μ - ε_ord) ≤
            Real.log (S.card : ℝ) + 1 * r ^ (ρ_sub + ε_ord) + 1 * r ^ (ρ_f - d + ε_ord) := by
        refine hfreq.mono fun r ⟨⟨hrE₄, hrEbad⟩, hAl_r, hS_r⟩ ↦ ?_
        have hr1 : 1 < r := hE₄_sub hrE₄
        have hsum_le :
            ∑ j ∈ S, maxMod (A j) r ≤ (S.card : ℝ) * Real.exp (r ^ (ρ_sub + ε_ord)) := by
          rw [← nsmul_eq_mul]
          refine Finset.sum_le_card_nsmul S _ _ fun j hj ↦ ?_
          by_cases hjk : j = k
          · subst hjk
            exact (hE₄_bd r hrE₄).le.trans (Real.exp_le_exp.mpr <|
              Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith))
          · exact hS_r j hj hjk
        have hmain := hAl_r.trans ((hE_bad_bd r hr1 hrEbad).trans
          (mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le))
        have hrhs_eq :
            (S.card : ℝ) * Real.exp (r ^ (ρ_sub + ε_ord)) * Real.exp (r ^ (ρ_f - d + ε_ord)) =
              Real.exp (Real.log (S.card : ℝ) + r ^ (ρ_sub + ε_ord) + r ^ (ρ_f - d + ε_ord)) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log hS_card]
        rw [hrhs_eq, Real.exp_le_exp] at hmain
        linarith
      have hμ'_pos : 0 < μ - ε_ord := by
        linarith [ENNReal.toReal_nonneg (a := max (lowerOrder (A k)) supJ)]
      have hres := le_of_frequently_mul_rpow_le one_pos hμ'_pos (by linarith) hfreq_rpow
      dsimp [gap] at hε_ord_le_gap; linarith
  · -- Cases (ii) & (iv): lowerOrder (A k) = lowerOrder (A l)
    have hτk_lt : maxModLowerType (A k) < maxModLowerType (A l) := h2 hk_eq.symm
    have hτ_pos : 0 < maxModLowerType (A l) := zero_le.trans_lt hτk_lt
    have hsup_lt : (J_eq.sup fun j ↦ maxModType (A j)) < maxModLowerType (A l) := by
      rw [Finset.sup_lt_iff hτ_pos]
      intro j hj
      obtain ⟨hjk, hjl, hj_ord⟩ := (Finset.mem_filter.mp hj).2
      exact h3 j hjk hjl hj_ord
    let τ_max : ℝ≥0∞ := max (maxModLowerType (A k)) (J_eq.sup fun j ↦ maxModType (A j))
    have hτ_max_lt : τ_max < maxModLowerType (A l) := max_lt hτk_lt hsup_lt
    refine htype_contradiction τ_max hτ_max_lt
      (fun j hj ↦ (Finset.le_sup (f := fun i ↦ maxModType (A i)) hj).trans (le_max_right _ _))
      fun {c_lo ε_type} _ hε_type_pos hc_lo_ge ↦ ?_
    have hτ_max_fin : τ_max < ⊤ := hτ_max_lt.trans_le le_top
    have hτk_fin : maxModLowerType (A k) < ⊤ := (le_max_left _ _).trans_lt hτ_max_fin
    have hτk_toReal : (maxModLowerType (A k)).toReal ≤ τ_max.toReal :=
      ENNReal.toReal_mono hτ_max_fin.ne (le_max_left _ _)
    obtain ⟨E₅, hE₅_sub, hE₅_inf, _, hE₅_bd⟩ :=
      lemma_2_6_repaired_toReal (hA k) (hk_eq.symm ▸ h1_pos) (hk_eq.symm ▸ h1_fin)
        hτk_fin hε_type_pos
    refine ⟨E₅, hE₅_sub, hE₅_inf, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr hrE₅
    have hbd_k := (hE₅_bd r hrE₅).le
    rw [hk_eq] at hbd_k
    exact hbd_k.trans (Real.exp_le_exp.mpr <|
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr.le μ))

/-- Non-homogeneous lower-order growth bound for meromorphic solutions to a pure linear difference
equation with entire coefficients across arbitrary indices `k, l : Fin (n + 2)`. -/
theorem theorem_A_nonhomogeneous {n : ℕ}
    {A : Fin (n + 2) → ℂ → ℂ} {c : Fin n → ℂ} {f : ℂ → ℂ} {k l : Fin (n + 2)}
    (hc0 : ∀ i, c i ≠ 0) (hc : Function.Injective c)
    (hA : ∀ j, Differentiable ℂ (A j))
    (h1_pos : 0 < lowerOrder (A l)) (h1_fin : lowerOrder (A l) < ⊤)
    (h1_k : lowerOrder (A k) ≤ lowerOrder (A l))
    (h1_j : ∀ j, j ≠ k → j ≠ l → nevanlinnaOrder (A j) ≤ lowerOrder (A l))
    (h2 : lowerOrder (A l) = lowerOrder (A k) → maxModLowerType (A k) < maxModLowerType (A l))
    (h3 : ∀ j, j ≠ k → j ≠ l → nevanlinnaOrder (A j) = lowerOrder (A l) →
      maxModType (A j) < maxModLowerType (A l))
    (hsol : IsMeroDiffSolution n A c f) (hnh : A (Fin.last (n + 1)) ≠ 0) :
    lowerOrder (A l) ≤ nevanlinnaOrder f := by
  rcases eq_top_or_lt_top (nevanlinnaOrder f) with htop | hfin_f
  · simp [htop]
  · have hle := theorem_A_order_le hc0 hc hA h1_pos h1_fin h1_k h1_j h2 h3 hsol hfin_f false hnh
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hle
    exact (ENNReal.toReal_le_toReal h1_fin.ne hfin_f.ne).mp hle

/-- Homogeneous lower-order growth bound for codiscretely non-zero meromorphic solutions to a pure
linear difference equation with entire coefficients across arbitrary indices `k, l : Fin (n + 2)`.
-/
theorem theorem_A_homogeneous {n : ℕ}
    {A : Fin (n + 2) → ℂ → ℂ} {c : Fin n → ℂ} {f : ℂ → ℂ} {k l : Fin (n + 2)}
    (hc0 : ∀ i, c i ≠ 0) (hc : Function.Injective c)
    (hA : ∀ j, Differentiable ℂ (A j))
    (h1_pos : 0 < lowerOrder (A l)) (h1_fin : lowerOrder (A l) < ⊤)
    (h1_k : lowerOrder (A k) ≤ lowerOrder (A l))
    (h1_j : ∀ j, j ≠ k → j ≠ l → nevanlinnaOrder (A j) ≤ lowerOrder (A l))
    (h2 : lowerOrder (A l) = lowerOrder (A k) → maxModLowerType (A k) < maxModLowerType (A l))
    (h3 : ∀ j, j ≠ k → j ≠ l → nevanlinnaOrder (A j) = lowerOrder (A l) →
      maxModType (A j) < maxModLowerType (A l))
    (hsol : IsMeroDiffSolution n A c f)
    (hhom : A (Fin.last (n + 1)) = 0) (hne : ¬ (f =ᶠ[codiscrete ℂ] 0)) :
    lowerOrder (A l) + 1 ≤ nevanlinnaOrder f := by
  rcases eq_top_or_lt_top (nevanlinnaOrder f) with htop | hfin_f
  · simp [htop]
  · have hle := theorem_A_order_le hc0 hc hA h1_pos h1_fin h1_k h1_j h2 h3 hsol hfin_f true
      ⟨hhom, hne⟩
    simp only [↓reduceIte] at hle
    have hadd_ne : lowerOrder (A l) + 1 ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨h1_fin.ne, ENNReal.one_ne_top⟩
    refine (ENNReal.toReal_le_toReal hadd_ne hfin_f.ne).mp ?_
    rw [ENNReal.toReal_add h1_fin.ne ENNReal.one_ne_top, ENNReal.toReal_one]
    linarith

/-- Combined non-homogeneous and homogeneous lower-order growth bounds for meromorphic solutions
to a pure linear difference equation with entire coefficients across all indices
`k, l : Fin (n + 2)`. -/
theorem theorem_A {n : ℕ}
    {A : Fin (n + 2) → ℂ → ℂ} {c : Fin n → ℂ} {f : ℂ → ℂ} {k l : Fin (n + 2)}
    (hc0 : ∀ i, c i ≠ 0) (hc : Function.Injective c)
    (hA : ∀ j, Differentiable ℂ (A j))
    (h1_pos : 0 < lowerOrder (A l)) (h1_fin : lowerOrder (A l) < ⊤)
    (h1_k : lowerOrder (A k) ≤ lowerOrder (A l))
    (h1_j : ∀ j, j ≠ k → j ≠ l → nevanlinnaOrder (A j) ≤ lowerOrder (A l))
    (h2 : lowerOrder (A l) = lowerOrder (A k) → maxModLowerType (A k) < maxModLowerType (A l))
    (h3 : ∀ j, j ≠ k → j ≠ l → nevanlinnaOrder (A j) = lowerOrder (A l) →
      maxModType (A j) < maxModLowerType (A l))
    (hsol : IsMeroDiffSolution n A c f) :
    (A (Fin.last (n + 1)) ≠ 0 → lowerOrder (A l) ≤ nevanlinnaOrder f) ∧
      (A (Fin.last (n + 1)) = 0 → ¬ (f =ᶠ[codiscrete ℂ] 0) →
        lowerOrder (A l) + 1 ≤ nevanlinnaOrder f) :=
  ⟨theorem_A_nonhomogeneous hc0 hc hA h1_pos h1_fin h1_k h1_j h2 h3 hsol,
    theorem_A_homogeneous hc0 hc hA h1_pos h1_fin h1_k h1_j h2 h3 hsol⟩

/-! ### Section 2: Pure Linear Difference Equations with Meromorphic Coefficients (Theorem B) -/

private lemma eventually_characteristic_le_meromorphic {n : ℕ}
    {A : Fin (n + 2) → ℂ → ℂ} {c : Fin n → ℂ} {f : ℂ → ℂ} {l : Fin (n + 2)}
    (hc0 : ∀ i, c i ≠ 0) (hc : Function.Injective c)
    (hA : ∀ j, Meromorphic (A j)) (h1_pos : 0 < lowerOrder (A l))
    (hsol : IsMeroDiffSolution n A c f) (hfin_f : nevanlinnaOrder f < ⊤)
    (hom : Bool)
    (hhom : if hom then A (Fin.last (n + 1)) =ᶠ[codiscrete ℂ] 0 ∧ ¬ (f =ᶠ[codiscrete ℂ] 0)
      else ¬ (A (Fin.last (n + 1)) =ᶠ[codiscrete ℂ] 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∃ K : ℝ, ∀ᶠ r : ℝ in atTop,
      characteristic (A l) ⊤ r ≤
        (∑ j ∈ Finset.univ.erase l, characteristic (A j) ⊤ r) +
          logCounting (A l) ⊤ r +
          C * r ^ ((nevanlinnaOrder f).toReal - (if hom then 1 else 0) + ε) + K := by
  let emb : Fin (n + 1) ↪ ℂ := ⟨extendShiftsZero c, injective_extendShiftsZero hc0 hc⟩
  have hf : Meromorphic f := hsol.meromorphic
  have hne : ¬ (f =ᶠ[codiscrete ℂ] 0) := by
    cases hom
    · exact not_eventuallyEq_zero_of_isMeroDiffSolution hsol hhom
    · exact hhom.2
  let Q : Fin (n + 2) → ℂ → ℂ := fun j z ↦ diffBasisVec c f j z / diffBasisVec c f l z
  have hQ_mero : ∀ j, Meromorphic (Q j) := fun j ↦
    (meromorphic_diffBasisVec c hf j).div (meromorphic_diffBasisVec c hf l)
  let term : Fin (n + 2) → ℂ → ℂ := fun j ↦ A j * Q j
  have hterm_mero : ∀ j, Meromorphic (term j) := fun j ↦ (hA j).mul (hQ_mero j)
  let S_act : Finset (Fin (n + 2)) :=
    if hom then (Finset.univ.erase l).erase (Fin.last (n + 1)) else Finset.univ.erase l
  have hS_sub : S_act ⊆ Finset.univ.erase l := by
    dsimp [S_act]; split_ifs
    · exact Finset.erase_subset _ _
    · exact Finset.Subset.rfl
  have hiso_act : (-A l) =ᶠ[codiscrete ℂ] ∑ j ∈ S_act, term j := by
    have hiso := eventuallyEq_codiscrete_neg_coeff_all hsol hne l
    cases hom
    · filter_upwards [hiso] with z hz
      simpa [S_act, term, Q, Finset.sum_apply] using hz
    · filter_upwards [hiso, hhom.1] with z hz hz0
      simp only [Pi.neg_apply] at hz ⊢
      rw [hz]
      dsimp only [S_act]
      simp only [↓reduceIte, Finset.sum_apply, term, Pi.mul_apply, Q]
      by_cases hmem : Fin.last (n + 1) ∈ Finset.univ.erase l
      · rw [← Finset.add_sum_erase _ _ hmem]; simp [hz0]
      · rw [Finset.erase_eq_of_notMem hmem]
  have hprox_step : ∀ {r : ℝ}, 1 ≤ r →
      characteristic (A l) ⊤ r ≤
        (∑ j ∈ Finset.univ.erase l, characteristic (A j) ⊤ r) +
          (∑ j ∈ S_act, proximity (Q j) ⊤ r) +
          logCounting (A l) ⊤ r + Real.log (S_act.card : ℝ) := by
    intro r hr1
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    have h1 : proximity (A l) ⊤ r = proximity (∑ j ∈ S_act, term j) ⊤ r := by
      rw [← ValueDistribution.proximity_neg (A l), proximity_congr_codiscrete hiso_act hr0]
    have h2 : proximity (∑ j ∈ S_act, term j) ⊤ r ≤
        (∑ j ∈ S_act, proximity (term j) ⊤ r) + Real.log (S_act.card : ℝ) := by
      simpa [Finset.sum_apply] using proximity_sum_top_le S_act term (fun j _ ↦ hterm_mero j) r
    have h3 : ∑ j ∈ S_act, proximity (term j) ⊤ r ≤
        (∑ j ∈ S_act, characteristic (A j) ⊤ r) + ∑ j ∈ S_act, proximity (Q j) ⊤ r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hmul := proximity_mul_top_le (hA j) (hQ_mero j) r
      rw [characteristic_eq_add_top]; simp only [Pi.add_apply] at hmul
      linarith [logCounting_nonneg (f := A j) (e := ⊤) hr1]
    have h4 : ∑ j ∈ S_act, characteristic (A j) ⊤ r ≤
        ∑ j ∈ Finset.univ.erase l, characteristic (A j) ⊤ r :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ characteristic_nonneg hr1
    rw [characteristic_eq_add_top (A l) r]; linarith
  cases hom
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    set α : ℝ := (nevanlinnaOrder f).toReal + ε
    have hbigO : (∑ j ∈ S_act, proximity (Q j) ⊤) =O[atTop] fun r : ℝ ↦ r ^ α := by
      refine IsBigO.sum fun j hj ↦ ?_
      have hjl : j ≠ l := (Finset.mem_erase.mp (hS_sub hj)).1
      rcases Fin.eq_castSucc_or_eq_last l with ⟨i₁, rfl⟩ | rfl
      · rcases Fin.eq_castSucc_or_eq_last j with ⟨i₂, rfl⟩ | rfl
        · have h7 := lemma_2_7 hf hfin_f (emb i₂) (emb i₁) hε
          have hQ_eq : Q i₂.castSucc = fun z ↦ f (z + emb i₂) / f (z + emb i₁) := by
            ext z; simp [Q, emb]
          rw [hQ_eq]
          refine h7.trans (IsBigO.of_bound 1 ?_)
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
          rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hr1) _),
            Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hr1) _)]
          exact Real.rpow_le_rpow_of_exponent_le hr1 (by dsimp [α]; linarith)
        · let g₁ : ℂ → ℂ := fun z ↦ f (z + emb i₁)
          have hg₁ : Meromorphic g₁ :=
            Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
          have hord₁ : nevanlinnaOrder g₁ = nevanlinnaOrder f :=
            lemma_2_3_nevanlinnaOrder hf (emb i₁)
          let C₁ : ℝ := max |Real.log ‖g₁ 0‖| |Real.log ‖meromorphicTrailingCoeffAt g₁ 0‖|
          have hQ_eq : Q (Fin.last (n + 1)) = -g₁⁻¹ := by
            ext z; simp [Q, g₁, emb, neg_div, one_div]
          rw [hQ_eq, ValueDistribution.proximity_neg]
          refine IsBigO.of_bound (1 + |C₁|) ?_
          filter_upwards [eventually_ge_atTop (1 : ℝ),
            eventually_characteristic_le_rpow (hord₁ ▸ hfin_f) hε] with r hr1 hTr
          rw [hord₁] at hTr
          have hinv := characteristic_sub_characteristic_inv_le hg₁ (R := r)
          have hprox_le : proximity g₁⁻¹ ⊤ r ≤ characteristic g₁⁻¹ ⊤ r := by
            rw [characteristic_eq_add_top]; linarith [logCounting_nonneg (f := g₁⁻¹) (e := ⊤) hr1]
          have hC₁_le : characteristic g₁⁻¹ ⊤ r - characteristic g₁ ⊤ r ≤ C₁ :=
            (le_abs_self _).trans (abs_sub_comm (characteristic g₁ ⊤ r) _ ▸ hinv)
          have h1_le_rpow : 1 ≤ r ^ α := Real.one_le_rpow hr1 (by dsimp [α]; positivity)
          rw [Real.norm_of_nonneg (proximity_nonneg r),
            Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hr1) α), add_mul, one_mul]
          have hC₁_abs : C₁ ≤ |C₁| * r ^ α :=
            (le_abs_self C₁).trans (le_mul_of_one_le_right (abs_nonneg C₁) h1_le_rpow)
          linarith
      · rcases Fin.eq_castSucc_or_eq_last j with ⟨i₂, rfl⟩ | rfl
        · let g₂ : ℂ → ℂ := fun z ↦ f (z + emb i₂)
          have hord₂ : nevanlinnaOrder g₂ = nevanlinnaOrder f :=
            lemma_2_3_nevanlinnaOrder hf (emb i₂)
          have hQ_eq : Q i₂.castSucc = -g₂ := by ext z; simp [Q, g₂, emb, div_neg, div_one]
          rw [hQ_eq, ValueDistribution.proximity_neg]
          refine IsBigO.of_bound 1 ?_
          filter_upwards [eventually_ge_atTop (1 : ℝ),
            eventually_characteristic_le_rpow (hord₂ ▸ hfin_f) hε] with r hr1 hTr
          rw [hord₂] at hTr
          have hprox_le : proximity g₂ ⊤ r ≤ characteristic g₂ ⊤ r := by
            rw [characteristic_eq_add_top]; linarith [logCounting_nonneg (f := g₂) (e := ⊤) hr1]
          rw [one_mul, Real.norm_of_nonneg (proximity_nonneg r),
            Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hr1) α)]
          exact hprox_le.trans hTr
        · exact absurd rfl hjl
    obtain ⟨C, hC⟩ := hbigO.bound
    refine ⟨C, Real.log (S_act.card : ℝ), ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ), hC] with r hr1 hCr
    simp only [Finset.sum_apply] at hCr
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ proximity_nonneg r),
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hr1) α)] at hCr
    linarith [hprox_step hr1]
  · simp only [↓reduceIte]
    rcases Fin.eq_castSucc_or_eq_last l with ⟨i₁, rfl⟩ | rfl
    · set α : ℝ := (nevanlinnaOrder f).toReal - 1 + ε
      have hmap_eq : ∀ r : ℝ, ∑ j ∈ S_act, proximity (Q j) ⊤ r =
          ∑ η ∈ (Finset.univ.erase i₁).map emb,
            proximity (fun z ↦ f (z + η) / f (z + emb i₁)) ⊤ r := by
        intro r
        have hS_eq :
            S_act = (Finset.univ.erase i₁).map ⟨Fin.castSucc, Fin.castSucc_injective _⟩ := by
          ext j
          simp only [S_act, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_map, Function.Embedding.coeFn_mk]
          rcases Fin.eq_castSucc_or_eq_last j with ⟨i₂, rfl⟩ | rfl
          · simp [Fin.castSucc_ne_last]
          · simp
        rw [hS_eq, Finset.sum_map, Finset.sum_map]
        refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
        have hQ_eq : Q i₂.castSucc = fun z ↦ f (z + emb i₂) / f (z + emb i₁) := by
          ext z; simp [Q, emb]
        dsimp only [Function.Embedding.coeFn_mk]
        rw [hQ_eq]
      have hbigO : (∑ η ∈ (Finset.univ.erase i₁).map emb,
          proximity (fun z ↦ f (z + η) / f (z + emb i₁)) ⊤) =O[atTop] fun r : ℝ ↦ r ^ α :=
        IsBigO.sum fun η _ ↦ lemma_2_7 hf hfin_f η (emb i₁) hε
      obtain ⟨C, hC⟩ := hbigO.bound
      refine ⟨C, Real.log (S_act.card : ℝ), ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℝ), hC] with r hr1 hCr
      simp only [Finset.sum_apply] at hCr
      rw [← hmap_eq r, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ proximity_nonneg r),
        Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hr1) α)] at hCr
      linarith [hprox_step hr1]
    · exfalso
      exact h1_pos.ne' (by rw [lowerOrder_congr_codiscrete hhom.1]; exact lowerOrder_const 0)

private lemma theorem_B_order_le {n : ℕ}
    {A : Fin (n + 2) → ℂ → ℂ} {c : Fin n → ℂ} {f : ℂ → ℂ} {k l : Fin (n + 2)}
    (hc0 : ∀ i, c i ≠ 0) (hc : Function.Injective c)
    (hA : ∀ j, Meromorphic (A j)) (h1_fin : lowerOrder (A l) < ⊤)
    (h1_k : lowerOrder (A k) ≤ lowerOrder (A l))
    (h1_j : ∀ j, j ≠ k → j ≠ l → nevanlinnaOrder (A j) ≤ lowerOrder (A l))
    (h2 : lowerOrder (A l) = lowerOrder (A k) → lowerType (A k) < lowerType (A l))
    (h3 : (∃ j, j ≠ l ∧ j ≠ k ∧ nevanlinnaOrder (A j) = lowerOrder (A l)) →
      (∑' j : {j : Fin (n + 2) // j ≠ l ∧ j ≠ k ∧ nevanlinnaOrder (A j) = lowerOrder (A l)},
        nevanlinnaType (A j)) < lowerType (A l))
    (h4 : lowerOrder (A l) = lowerOrder (A k) →
      (∃ j, j ≠ l ∧ j ≠ k ∧ nevanlinnaOrder (A j) = lowerOrder (A l)) →
      (∑' j : {j : Fin (n + 2) // j ≠ l ∧ j ≠ k ∧ nevanlinnaOrder (A j) = lowerOrder (A l)},
        nevanlinnaType (A j)) + lowerType (A k) < lowerType (A l))
    (h5 : poleConvergenceExponent (A l) < lowerOrder (A l))
    (hsol : IsMeroDiffSolution n A c f) (hfin_f : nevanlinnaOrder f < ⊤)
    (hom : Bool)
    (hhom : if hom then A (Fin.last (n + 1)) =ᶠ[codiscrete ℂ] 0 ∧ ¬ (f =ᶠ[codiscrete ℂ] 0)
      else ¬ (A (Fin.last (n + 1)) =ᶠ[codiscrete ℂ] 0)) :
    (lowerOrder (A l)).toReal ≤ (nevanlinnaOrder f).toReal - (if hom then 1 else 0) := by
  classical
  have h1_pos : 0 < lowerOrder (A l) := zero_le.trans_lt h5
  have hpole_fin : poleConvergenceExponent (A l) < ⊤ := h5.trans h1_fin
  set μ : ℝ := (lowerOrder (A l)).toReal
  set ρ_f : ℝ := (nevanlinnaOrder f).toReal
  set d : ℝ := if hom then 1 else 0
  have hμ_pos : 0 < μ := ENNReal.toReal_pos h1_pos.ne' h1_fin.ne
  let S : Finset (Fin (n + 2)) := Finset.univ.erase l
  let J_eq : Finset (Fin (n + 2)) :=
    Finset.univ.filter fun j ↦ j ≠ l ∧ j ≠ k ∧ nevanlinnaOrder (A j) = lowerOrder (A l)
  have hJ_tsum : (∑ j ∈ J_eq, nevanlinnaType (A j)) =
      ∑' j : {j : Fin (n + 2) // j ≠ l ∧ j ≠ k ∧ nevanlinnaOrder (A j) = lowerOrder (A l)},
        nevanlinnaType (A j) := by
    rw [tsum_fintype]
    exact Finset.sum_subtype J_eq (fun _ ↦ by simp [J_eq]) fun j ↦ nevanlinnaType (A j)
  have hsub_ord : ∀ j ∈ S, j ≠ k → j ∉ J_eq → nevanlinnaOrder (A j) < lowerOrder (A l) := by
    intro j hj hjk hjJ
    have hjl : j ≠ l := (Finset.mem_erase.mp hj).1
    exact lt_of_le_of_ne (h1_j j hjk hjl) fun heq ↦
      hjJ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjl, hjk, heq⟩)
  let supSub : ℝ≥0∞ :=
    ((S.erase k).filter fun j ↦ j ∉ J_eq).sup fun j ↦ nevanlinnaOrder (A j)
  have hsupSub_lt : supSub < lowerOrder (A l) := by
    rw [Finset.sup_lt_iff h1_pos]
    intro j hj
    obtain ⟨hj_ek, hj_notJ⟩ := Finset.mem_filter.mp hj
    obtain ⟨hjk, hjS⟩ := Finset.mem_erase.mp hj_ek
    exact hsub_ord j hjS hjk hj_notJ
  by_contra! hlt_goal
  set gap : ℝ := (μ - (ρ_f - d)) / 4
  have hgap_pos : 0 < gap := by dsimp [gap]; linarith
  rcases lt_or_eq_of_le h1_k with hk_lt | hk_eq
  · let maxSub : ℝ≥0∞ := max (max (lowerOrder (A k)) supSub) (poleConvergenceExponent (A l))
    have hmaxSub_lt : maxSub < lowerOrder (A l) := max_lt (max_lt hk_lt hsupSub_lt) h5
    have hmaxSub_fin : maxSub < ⊤ := hmaxSub_lt.trans h1_fin
    set β₀ : ℝ := maxSub.toReal
    have hβ₀_lt : β₀ < μ := (ENNReal.toReal_lt_toReal hmaxSub_fin.ne h1_fin.ne).mpr hmaxSub_lt
    have hpole_toReal : (poleConvergenceExponent (A l)).toReal ≤ β₀ :=
      ENNReal.toReal_mono hmaxSub_fin.ne (le_max_right _ _)
    have hk_toReal : (lowerOrder (A k)).toReal ≤ β₀ :=
      ENNReal.toReal_mono hmaxSub_fin.ne ((le_max_left _ _).trans (le_max_left _ _))
    have hSub_bound : ∀ {ε_s : ℝ}, 0 < ε_s → ∀ᶠ r : ℝ in atTop,
        ∀ j ∈ (S.erase k).filter (fun i ↦ i ∉ J_eq),
          characteristic (A j) ⊤ r ≤ r ^ (β₀ + ε_s) := by
      intro ε_s hε_s
      refine eventually_all.mpr fun j ↦ ?_
      by_cases hjF : j ∈ (S.erase k).filter (fun i ↦ i ∉ J_eq)
      · have hj_le : nevanlinnaOrder (A j) ≤ maxSub :=
          ((Finset.le_sup (f := fun i ↦ nevanlinnaOrder (A i)) hjF).trans
            (le_max_right _ _)).trans (le_max_left _ _)
        have hj_fin : nevanlinnaOrder (A j) < ⊤ := hj_le.trans_lt hmaxSub_fin
        have hj_toReal : (nevanlinnaOrder (A j)).toReal ≤ β₀ :=
          ENNReal.toReal_mono hmaxSub_fin.ne hj_le
        filter_upwards [eventually_ge_atTop (1 : ℝ),
          eventually_characteristic_le_rpow hj_fin hε_s] with r hr1 hbd _
        exact hbd.trans (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hjF
    by_cases hJ : J_eq.Nonempty
    · -- Case (iii): lowerOrder (A k) < lowerOrder (A l) and J_eq.Nonempty
      obtain ⟨j₀, hj₀⟩ := hJ
      have hsum_lt : (∑ j ∈ J_eq, nevanlinnaType (A j)) < lowerType (A l) :=
        hJ_tsum ▸ h3 ⟨j₀, (Finset.mem_filter.mp hj₀).2⟩
      obtain ⟨q, hq_gt, hq_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hsum_lt
      have hsum_fin : (∑ j ∈ J_eq, nevanlinnaType (A j)) < ⊤ := hq_gt.trans_le le_top
      have hτj_fin : ∀ j ∈ J_eq, nevanlinnaType (A j) < ⊤ := fun j hj ↦
        (Finset.single_le_sum (fun _ _ ↦ zero_le) hj).trans_lt hsum_fin
      set τ₁ : ℝ := ∑ j ∈ J_eq, (nevanlinnaType (A j)).toReal
      have hτ₁_lt : τ₁ < (q : ℝ) := by
        rw [show τ₁ = (∑ j ∈ J_eq, nevanlinnaType (A j)).toReal from
          (ENNReal.toReal_sum fun j hj ↦ (hτj_fin j hj).ne).symm]
        exact (ENNReal.toReal_lt_toReal hsum_fin.ne ENNReal.coe_ne_top).mpr hq_gt
      set ε_type : ℝ := ((q : ℝ) - τ₁) / (2 * ((J_eq.card : ℝ) + 1))
      have hε_type_pos : 0 < ε_type := div_pos (by linarith) (by positivity)
      set c_lo : ℝ := τ₁ + (J_eq.card : ℝ) * ε_type
      have hc_lo_lt : c_lo < (q : ℝ) := by
        have h1 : (J_eq.card : ℝ) * ε_type < ((q : ℝ) - τ₁) / 2 := by
          dsimp [ε_type]; rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
          nlinarith [Nat.cast_nonneg (α := ℝ) J_eq.card]
        dsimp [c_lo]; linarith
      set ε_sub : ℝ := (μ - β₀) / 2
      have hε_sub_pos : 0 < ε_sub := by dsimp [ε_sub]; linarith
      obtain ⟨C, K, hchar_ev⟩ :=
        eventually_characteristic_le_meromorphic hc0 hc hA h1_pos hsol hfin_f hom hhom hgap_pos
      obtain ⟨E₇, _, hE₇_inf, hE₇_bd⟩ := lemma_2_9 (hA k) (hk_lt.trans h1_fin) hε_sub_pos
      have hAl_ev : ∀ᶠ r : ℝ in atTop, (q : ℝ) * r ^ μ ≤ characteristic (A l) ⊤ r :=
        eventually_mul_le_characteristic_of_lt_lowerType q.coe_nonneg
          (by rwa [ENNReal.ofReal_coe_nnreal])
      have hJ_ev : ∀ᶠ r : ℝ in atTop, ∀ j ∈ J_eq,
          characteristic (A j) ⊤ r ≤ ((nevanlinnaType (A j)).toReal + ε_type) * r ^ μ := by
        refine eventually_all.mpr fun j ↦ ?_
        by_cases hjJ : j ∈ J_eq
        · have hord_eq : nevanlinnaOrder (A j) = lowerOrder (A l) :=
            (Finset.mem_filter.mp hjJ).2.2.2
          filter_upwards [eventually_characteristic_le_type_mul (hord_eq ▸ h1_pos)
            (hord_eq ▸ h1_fin) (hτj_fin j hjJ) hε_type_pos] with r hr _
          rwa [hord_eq] at hr
        · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hjJ
      have hfreq :=
        (frequently_notMem_atTop_of_not_hasFiniteLogMeasure hE₇_inf
          hasFiniteLogMeasure_empty).and_eventually
          ((eventually_ge_atTop (1 : ℝ)).and (hchar_ev.and (hAl_ev.and (hJ_ev.and
            ((hSub_bound hε_sub_pos).and
              (eventually_logCounting_le_rpow hpole_fin hε_sub_pos))))))
      have hfreq_rpow : ∃ᶠ r : ℝ in atTop,
          ((q : ℝ) - c_lo) * r ^ μ ≤
            K + ((S.card : ℝ) + 1) * r ^ (β₀ + ε_sub) + C * r ^ (ρ_f - d + gap) := by
        refine hfreq.mono fun r ⟨⟨hrE₇, _⟩, hr1, hchar_r, hAl_r, hJ_r, hSub_r, hpole_r⟩ ↦ ?_
        have hN_le : logCounting (A l) ⊤ r ≤ r ^ (β₀ + ε_sub) :=
          hpole_r.trans (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
        have hAk_le : characteristic (A k) ⊤ r ≤ r ^ (β₀ + ε_sub) :=
          (hE₇_bd r hrE₇).le.trans (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
        have hpart : ∑ j ∈ S, characteristic (A j) ⊤ r ≤
            (∑ j ∈ J_eq, characteristic (A j) ⊤ r) +
              ∑ j ∈ S.filter (fun i ↦ i ∉ J_eq), characteristic (A j) ⊤ r := by
          rw [← Finset.sum_filter_add_sum_filter_not S (fun i ↦ i ∈ J_eq)]
          exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj ↦ (Finset.mem_filter.mp hj).2) fun _ _ _ ↦ characteristic_nonneg hr1) le_rfl
        have hJ_sum : ∑ j ∈ J_eq, characteristic (A j) ⊤ r ≤ c_lo * r ^ μ := by
          calc ∑ j ∈ J_eq, characteristic (A j) ⊤ r
              ≤ ∑ j ∈ J_eq, ((nevanlinnaType (A j)).toReal + ε_type) * r ^ μ :=
                Finset.sum_le_sum fun j hj ↦ hJ_r j hj
            _ = c_lo * r ^ μ := by
                rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have hSub_sum : ∑ j ∈ S.filter (fun i ↦ i ∉ J_eq), characteristic (A j) ⊤ r ≤
            (S.card : ℝ) * r ^ (β₀ + ε_sub) := by
          calc ∑ j ∈ S.filter (fun i ↦ i ∉ J_eq), characteristic (A j) ⊤ r
              ≤ ∑ _j ∈ S.filter (fun i ↦ i ∉ J_eq), r ^ (β₀ + ε_sub) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                obtain ⟨hjS, hjnotJ⟩ := Finset.mem_filter.mp hj
                by_cases hjk : j = k
                · subst hjk; exact hAk_le
                · exact hSub_r j (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hjk, hjS⟩, hjnotJ⟩)
            _ ≤ (S.card : ℝ) * r ^ (β₀ + ε_sub) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le S _)
                  (Real.rpow_nonneg (zero_le_one.trans hr1) _)
        linarith
      have hres := le_of_frequently_mul_rpow_le (sub_pos.mpr hc_lo_lt) hμ_pos
        (by dsimp [ε_sub]; linarith) hfreq_rpow
      dsimp [gap] at hres; linarith
    · -- Case (i): lowerOrder (A k) < lowerOrder (A l) and J_eq = ∅
      have hJ_empty : J_eq = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
      set ε_ord : ℝ := min gap ((μ - β₀) / 3)
      have hε_ord_pos : 0 < ε_ord := lt_min hgap_pos (by linarith)
      have hε_ord_le_gap : ε_ord ≤ gap := min_le_left _ _
      have hε_ord_lt : 3 * ε_ord ≤ μ - β₀ := by
        linarith [show ε_ord ≤ (μ - β₀) / 3 from min_le_right _ _]
      obtain ⟨C, K, hchar_ev⟩ :=
        eventually_characteristic_le_meromorphic hc0 hc hA h1_pos hsol hfin_f hom hhom hε_ord_pos
      obtain ⟨E₇, _, hE₇_inf, hE₇_bd⟩ := lemma_2_9 (hA k) (hk_lt.trans h1_fin) hε_ord_pos
      have hfreq :=
        (frequently_notMem_atTop_of_not_hasFiniteLogMeasure hE₇_inf
          hasFiniteLogMeasure_empty).and_eventually
          ((eventually_ge_atTop (1 : ℝ)).and (hchar_ev.and
            ((eventually_rpow_le_characteristic h1_pos h1_fin hε_ord_pos).and
              ((hSub_bound hε_ord_pos).and
                (eventually_logCounting_le_rpow hpole_fin hε_ord_pos)))))
      have hfreq_rpow : ∃ᶠ r : ℝ in atTop,
          1 * r ^ (μ - ε_ord) ≤
            K + ((S.card : ℝ) + 1) * r ^ (β₀ + ε_ord) + C * r ^ (ρ_f - d + ε_ord) := by
        refine hfreq.mono fun r ⟨⟨hrE₇, _⟩, hr1, hchar_r, hAl_r, hSub_r, hpole_r⟩ ↦ ?_
        have hN_le : logCounting (A l) ⊤ r ≤ r ^ (β₀ + ε_ord) :=
          hpole_r.trans (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
        have hAk_le : characteristic (A k) ⊤ r ≤ r ^ (β₀ + ε_ord) :=
          (hE₇_bd r hrE₇).le.trans (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
        have hsum_le : ∑ j ∈ S, characteristic (A j) ⊤ r ≤ (S.card : ℝ) * r ^ (β₀ + ε_ord) := by
          rw [← nsmul_eq_mul]
          refine Finset.sum_le_card_nsmul S _ _ fun j hj ↦ ?_
          by_cases hjk : j = k
          · subst hjk; exact hAk_le
          · exact hSub_r j
              (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hjk, hj⟩, by simp [hJ_empty]⟩)
        linarith
      have hμ'_pos : 0 < μ - ε_ord := by linarith [ENNReal.toReal_nonneg (a := maxSub)]
      have hres := le_of_frequently_mul_rpow_le one_pos hμ'_pos (by linarith) hfreq_rpow
      dsimp [gap] at hε_ord_le_gap; linarith
  · -- Cases (ii) & (iv): lowerOrder (A k) = lowerOrder (A l)
    have hkl : k ≠ l := by rintro rfl; exact lt_irrefl _ (h2 rfl)
    have hsum_lt : (∑ j ∈ J_eq, nevanlinnaType (A j)) + lowerType (A k) < lowerType (A l) := by
      by_cases hJ : J_eq.Nonempty
      · obtain ⟨j₀, hj₀⟩ := hJ
        rw [hJ_tsum]
        exact h4 hk_eq.symm ⟨j₀, (Finset.mem_filter.mp hj₀).2⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hJ, Finset.sum_empty, zero_add]
        exact h2 hk_eq.symm
    obtain ⟨q, hq_gt, hq_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hsum_lt
    have htot_fin : (∑ j ∈ J_eq, nevanlinnaType (A j)) + lowerType (A k) < ⊤ :=
      hq_gt.trans_le le_top
    have hsum_fin : (∑ j ∈ J_eq, nevanlinnaType (A j)) < ⊤ := le_self_add.trans_lt htot_fin
    have hτk_fin : lowerType (A k) < ⊤ := le_add_self.trans_lt htot_fin
    have hτj_fin : ∀ j ∈ J_eq, nevanlinnaType (A j) < ⊤ := fun j hj ↦
      (Finset.single_le_sum (fun _ _ ↦ zero_le) hj).trans_lt hsum_fin
    set τ_tot : ℝ := (∑ j ∈ J_eq, (nevanlinnaType (A j)).toReal) + (lowerType (A k)).toReal
    have hτ_tot_lt : τ_tot < (q : ℝ) := by
      rw [show τ_tot = ((∑ j ∈ J_eq, nevanlinnaType (A j)) + lowerType (A k)).toReal by
        rw [ENNReal.toReal_add hsum_fin.ne hτk_fin.ne,
          ENNReal.toReal_sum fun j hj ↦ (hτj_fin j hj).ne]]
      exact (ENNReal.toReal_lt_toReal htot_fin.ne ENNReal.coe_ne_top).mpr hq_gt
    set ε_type : ℝ := ((q : ℝ) - τ_tot) / (2 * ((J_eq.card : ℝ) + 1))
    have hε_type_pos : 0 < ε_type := div_pos (by linarith) (by positivity)
    set c_lo : ℝ := τ_tot + ((J_eq.card : ℝ) + 1) * ε_type
    have hc_lo_lt : c_lo < (q : ℝ) := by
      have hpos : (0 : ℝ) < (J_eq.card : ℝ) + 1 := by positivity
      have h1 : ((J_eq.card : ℝ) + 1) * ε_type = ((q : ℝ) - τ_tot) / 2 := by
        dsimp [ε_type]; field_simp [hpos.ne']
      dsimp [c_lo]; linarith
    let maxSub : ℝ≥0∞ := max supSub (poleConvergenceExponent (A l))
    have hmaxSub_lt : maxSub < lowerOrder (A l) := max_lt hsupSub_lt h5
    have hmaxSub_fin : maxSub < ⊤ := hmaxSub_lt.trans h1_fin
    set β₀ : ℝ := maxSub.toReal
    have hβ₀_lt : β₀ < μ := (ENNReal.toReal_lt_toReal hmaxSub_fin.ne h1_fin.ne).mpr hmaxSub_lt
    set ε_sub : ℝ := (μ - β₀) / 2
    have hε_sub_pos : 0 < ε_sub := by dsimp [ε_sub]; linarith
    obtain ⟨C, K, hchar_ev⟩ :=
      eventually_characteristic_le_meromorphic hc0 hc hA h1_pos hsol hfin_f hom hhom hgap_pos
    obtain ⟨E₈, _, hE₈_inf, hE₈_bd⟩ :=
      lemma_2_10_toReal (hA k) (hk_eq.symm ▸ h1_pos) (hk_eq.symm ▸ h1_fin) hτk_fin hε_type_pos
    have hAl_ev : ∀ᶠ r : ℝ in atTop, (q : ℝ) * r ^ μ ≤ characteristic (A l) ⊤ r :=
      eventually_mul_le_characteristic_of_lt_lowerType q.coe_nonneg
        (by rwa [ENNReal.ofReal_coe_nnreal])
    have hJ_ev : ∀ᶠ r : ℝ in atTop, ∀ j ∈ J_eq,
        characteristic (A j) ⊤ r ≤ ((nevanlinnaType (A j)).toReal + ε_type) * r ^ μ := by
      refine eventually_all.mpr fun j ↦ ?_
      by_cases hjJ : j ∈ J_eq
      · have hord_eq : nevanlinnaOrder (A j) = lowerOrder (A l) := (Finset.mem_filter.mp hjJ).2.2.2
        filter_upwards [eventually_characteristic_le_type_mul (hord_eq ▸ h1_pos)
          (hord_eq ▸ h1_fin) (hτj_fin j hjJ) hε_type_pos] with r hr _
        rwa [hord_eq] at hr
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hjJ
    have hSub_ev : ∀ᶠ r : ℝ in atTop,
        ∀ j ∈ (S.erase k).filter (fun i ↦ i ∉ J_eq),
          characteristic (A j) ⊤ r ≤ r ^ (β₀ + ε_sub) := by
      refine eventually_all.mpr fun j ↦ ?_
      by_cases hjF : j ∈ (S.erase k).filter (fun i ↦ i ∉ J_eq)
      · have hj_le : nevanlinnaOrder (A j) ≤ maxSub :=
          (Finset.le_sup (f := fun i ↦ nevanlinnaOrder (A i)) hjF).trans (le_max_left _ _)
        have hj_fin : nevanlinnaOrder (A j) < ⊤ := hj_le.trans_lt hmaxSub_fin
        have hj_toReal : (nevanlinnaOrder (A j)).toReal ≤ β₀ :=
          ENNReal.toReal_mono hmaxSub_fin.ne hj_le
        filter_upwards [eventually_ge_atTop (1 : ℝ),
          eventually_characteristic_le_rpow hj_fin hε_sub_pos] with r hr1 hbd _
        exact hbd.trans (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hjF
    have hpole_toReal : (poleConvergenceExponent (A l)).toReal ≤ β₀ :=
      ENNReal.toReal_mono hmaxSub_fin.ne (le_max_right _ _)
    have hfreq :=
      (frequently_notMem_atTop_of_not_hasFiniteLogMeasure hE₈_inf
        hasFiniteLogMeasure_empty).and_eventually
        ((eventually_ge_atTop (1 : ℝ)).and (hchar_ev.and (hAl_ev.and (hJ_ev.and
          (hSub_ev.and (eventually_logCounting_le_rpow hpole_fin hε_sub_pos))))))
    have hfreq_rpow : ∃ᶠ r : ℝ in atTop,
        ((q : ℝ) - c_lo) * r ^ μ ≤
          K + ((S.card : ℝ) + 1) * r ^ (β₀ + ε_sub) + C * r ^ (ρ_f - d + gap) := by
      refine hfreq.mono fun r ⟨⟨hrE₈, _⟩, hr1, hchar_r, hAl_r, hJ_r, hSub_r, hpole_r⟩ ↦ ?_
      have hN_le : logCounting (A l) ⊤ r ≤ r ^ (β₀ + ε_sub) :=
        hpole_r.trans (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
      have hAk_le : characteristic (A k) ⊤ r ≤ ((lowerType (A k)).toReal + ε_type) * r ^ μ := by
        have hbd := (hE₈_bd r hrE₈).le; rwa [hk_eq] at hbd
      have hkS : k ∈ S := Finset.mem_erase.mpr ⟨hkl, Finset.mem_univ k⟩
      have hsum_erase_k : ∑ j ∈ S, characteristic (A j) ⊤ r =
          characteristic (A k) ⊤ r + ∑ j ∈ S.erase k, characteristic (A j) ⊤ r :=
        (Finset.add_sum_erase S (fun j ↦ characteristic (A j) ⊤ r) hkS).symm
      have hpart : ∑ j ∈ S.erase k, characteristic (A j) ⊤ r ≤
          (∑ j ∈ J_eq, characteristic (A j) ⊤ r) +
            ∑ j ∈ (S.erase k).filter (fun i ↦ i ∉ J_eq), characteristic (A j) ⊤ r := by
        rw [← Finset.sum_filter_add_sum_filter_not (S.erase k) (fun i ↦ i ∈ J_eq)]
        exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj ↦ (Finset.mem_filter.mp hj).2) fun _ _ _ ↦ characteristic_nonneg hr1) le_rfl
      have hJ_sum : ∑ j ∈ J_eq, characteristic (A j) ⊤ r ≤
          ((∑ j ∈ J_eq, (nevanlinnaType (A j)).toReal) + (J_eq.card : ℝ) * ε_type) * r ^ μ := by
        calc ∑ j ∈ J_eq, characteristic (A j) ⊤ r
            ≤ ∑ j ∈ J_eq, ((nevanlinnaType (A j)).toReal + ε_type) * r ^ μ :=
              Finset.sum_le_sum fun j hj ↦ hJ_r j hj
          _ = ((∑ j ∈ J_eq, (nevanlinnaType (A j)).toReal) +
                (J_eq.card : ℝ) * ε_type) * r ^ μ := by
              rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hSub_sum : ∑ j ∈ (S.erase k).filter (fun i ↦ i ∉ J_eq), characteristic (A j) ⊤ r ≤
          (S.card : ℝ) * r ^ (β₀ + ε_sub) := by
        calc ∑ j ∈ (S.erase k).filter (fun i ↦ i ∉ J_eq), characteristic (A j) ⊤ r
            ≤ ∑ _j ∈ (S.erase k).filter (fun i ↦ i ∉ J_eq), r ^ (β₀ + ε_sub) :=
              Finset.sum_le_sum fun j hj ↦ hSub_r j hj
          _ ≤ (S.card : ℝ) * r ^ (β₀ + ε_sub) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (zero_le_one.trans hr1) _)
              exact_mod_cast (Finset.card_filter_le _ _).trans
                (Finset.card_le_card (Finset.erase_subset k S))
      have hc_lo_eq : ((lowerType (A k)).toReal + ε_type) * r ^ μ +
          ((∑ j ∈ J_eq, (nevanlinnaType (A j)).toReal) + (J_eq.card : ℝ) * ε_type) * r ^ μ =
          c_lo * r ^ μ := by dsimp [c_lo, τ_tot]; ring
      linarith
    have hres := le_of_frequently_mul_rpow_le (sub_pos.mpr hc_lo_lt) hμ_pos
      (by dsimp [ε_sub]; linarith) hfreq_rpow
    dsimp [gap] at hres; linarith

/-- Generalized lower-order growth bounds for meromorphic solutions to a pure linear difference
equation with meromorphic coefficients across all indices `k, l : Fin (n + 2)` (without requiring
`lowerType (A l) < ⊤`). -/
theorem theorem_B_general {n : ℕ}
    {A : Fin (n + 2) → ℂ → ℂ} {c : Fin n → ℂ} {f : ℂ → ℂ} {k l : Fin (n + 2)}
    (hc0 : ∀ i, c i ≠ 0) (hc : Function.Injective c)
    (hA : ∀ j, Meromorphic (A j)) (h1_fin : lowerOrder (A l) < ⊤)
    (h1_k : lowerOrder (A k) ≤ lowerOrder (A l))
    (h1_j : ∀ j, j ≠ k → j ≠ l → nevanlinnaOrder (A j) ≤ lowerOrder (A l))
    (h2 : lowerOrder (A l) = lowerOrder (A k) → lowerType (A k) < lowerType (A l))
    (h3 : (∃ j, j ≠ l ∧ j ≠ k ∧ nevanlinnaOrder (A j) = lowerOrder (A l)) →
      (∑' j : {j : Fin (n + 2) // j ≠ l ∧ j ≠ k ∧ nevanlinnaOrder (A j) = lowerOrder (A l)},
        nevanlinnaType (A j)) < lowerType (A l))
    (h4 : lowerOrder (A l) = lowerOrder (A k) →
      (∃ j, j ≠ l ∧ j ≠ k ∧ nevanlinnaOrder (A j) = lowerOrder (A l)) →
      (∑' j : {j : Fin (n + 2) // j ≠ l ∧ j ≠ k ∧ nevanlinnaOrder (A j) = lowerOrder (A l)},
        nevanlinnaType (A j)) + lowerType (A k) < lowerType (A l))
    (h5 : poleConvergenceExponent (A l) < lowerOrder (A l))
    (hsol : IsMeroDiffSolution n A c f) :
    (¬ (A (Fin.last (n + 1)) =ᶠ[codiscrete ℂ] 0) → lowerOrder (A l) ≤ nevanlinnaOrder f) ∧
      (A (Fin.last (n + 1)) =ᶠ[codiscrete ℂ] 0 → ¬ (f =ᶠ[codiscrete ℂ] 0) →
        lowerOrder (A l) + 1 ≤ nevanlinnaOrder f) := by
  refine ⟨fun hnh ↦ ?_, fun hhom hne ↦ ?_⟩
  · rcases eq_top_or_lt_top (nevanlinnaOrder f) with htop | hfin_f
    · simp [htop]
    · have hle := theorem_B_order_le hc0 hc hA h1_fin h1_k h1_j h2 h3 h4 h5 hsol hfin_f false hnh
      simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hle
      exact (ENNReal.toReal_le_toReal h1_fin.ne hfin_f.ne).mp hle
  · rcases eq_top_or_lt_top (nevanlinnaOrder f) with htop | hfin_f
    · simp [htop]
    · have hle := theorem_B_order_le hc0 hc hA h1_fin h1_k h1_j h2 h3 h4 h5 hsol hfin_f true
        ⟨hhom, hne⟩
      simp only [↓reduceIte] at hle
      have hadd_ne : lowerOrder (A l) + 1 ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨h1_fin.ne, ENNReal.one_ne_top⟩
      refine (ENNReal.toReal_le_toReal hadd_ne hfin_f.ne).mp ?_
      rw [ENNReal.toReal_add h1_fin.ne ENNReal.one_ne_top, ENNReal.toReal_one]
      linarith

/-- Non-homogeneous lower-order growth bound for meromorphic solutions to a pure linear difference
equation with meromorphic coefficients across all indices `k, l : Fin (n + 2)`. -/
theorem theorem_B_nonhomogeneous {n : ℕ}
    {A : Fin (n + 2) → ℂ → ℂ} {c : Fin n → ℂ} {f : ℂ → ℂ} {k l : Fin (n + 2)}
    (hc0 : ∀ i, c i ≠ 0) (hc : Function.Injective c)
    (hA : ∀ j, Meromorphic (A j)) (h1_fin : lowerOrder (A l) < ⊤)
    (h1_k : lowerOrder (A k) ≤ lowerOrder (A l))
    (h1_j : ∀ j, j ≠ k → j ≠ l → nevanlinnaOrder (A j) ≤ lowerOrder (A l))
    (h2 : lowerOrder (A l) = lowerOrder (A k) → lowerType (A k) < lowerType (A l))
    (h3 : (∃ j, j ≠ l ∧ j ≠ k ∧ nevanlinnaOrder (A j) = lowerOrder (A l)) →
      (∑' j : {j : Fin (n + 2) // j ≠ l ∧ j ≠ k ∧ nevanlinnaOrder (A j) = lowerOrder (A l)},
        nevanlinnaType (A j)) < lowerType (A l) ∧ lowerType (A l) < ⊤)
    (h4 : lowerOrder (A l) = lowerOrder (A k) →
      (∃ j, j ≠ l ∧ j ≠ k ∧ nevanlinnaOrder (A j) = lowerOrder (A l)) →
      (∑' j : {j : Fin (n + 2) // j ≠ l ∧ j ≠ k ∧ nevanlinnaOrder (A j) = lowerOrder (A l)},
        nevanlinnaType (A j)) + lowerType (A k) < lowerType (A l) ∧ lowerType (A l) < ⊤)
    (h5 : poleConvergenceExponent (A l) < lowerOrder (A l))
    (hsol : IsMeroDiffSolution n A c f)
    (hnh : ¬ (A (Fin.last (n + 1)) =ᶠ[codiscrete ℂ] 0)) :
    lowerOrder (A l) ≤ nevanlinnaOrder f :=
  (theorem_B_general hc0 hc hA h1_fin h1_k h1_j h2 (fun hex ↦ (h3 hex).1)
    (fun heq hex ↦ (h4 heq hex).1) h5 hsol).1 hnh

/-- Homogeneous lower-order growth bound for codiscretely non-zero meromorphic solutions to a pure
linear difference equation with meromorphic coefficients across all indices `k, l : Fin (n + 2)`.
-/
theorem theorem_B_homogeneous {n : ℕ}
    {A : Fin (n + 2) → ℂ → ℂ} {c : Fin n → ℂ} {f : ℂ → ℂ} {k l : Fin (n + 2)}
    (hc0 : ∀ i, c i ≠ 0) (hc : Function.Injective c)
    (hA : ∀ j, Meromorphic (A j)) (h1_fin : lowerOrder (A l) < ⊤)
    (h1_k : lowerOrder (A k) ≤ lowerOrder (A l))
    (h1_j : ∀ j, j ≠ k → j ≠ l → nevanlinnaOrder (A j) ≤ lowerOrder (A l))
    (h2 : lowerOrder (A l) = lowerOrder (A k) → lowerType (A k) < lowerType (A l))
    (h3 : (∃ j, j ≠ l ∧ j ≠ k ∧ nevanlinnaOrder (A j) = lowerOrder (A l)) →
      (∑' j : {j : Fin (n + 2) // j ≠ l ∧ j ≠ k ∧ nevanlinnaOrder (A j) = lowerOrder (A l)},
        nevanlinnaType (A j)) < lowerType (A l) ∧ lowerType (A l) < ⊤)
    (h4 : lowerOrder (A l) = lowerOrder (A k) →
      (∃ j, j ≠ l ∧ j ≠ k ∧ nevanlinnaOrder (A j) = lowerOrder (A l)) →
      (∑' j : {j : Fin (n + 2) // j ≠ l ∧ j ≠ k ∧ nevanlinnaOrder (A j) = lowerOrder (A l)},
        nevanlinnaType (A j)) + lowerType (A k) < lowerType (A l) ∧ lowerType (A l) < ⊤)
    (h5 : poleConvergenceExponent (A l) < lowerOrder (A l))
    (hsol : IsMeroDiffSolution n A c f)
    (hhom : A (Fin.last (n + 1)) =ᶠ[codiscrete ℂ] 0)
    (hne : ¬ (f =ᶠ[codiscrete ℂ] 0)) :
    lowerOrder (A l) + 1 ≤ nevanlinnaOrder f :=
  (theorem_B_general hc0 hc hA h1_fin h1_k h1_j h2 (fun hex ↦ (h3 hex).1)
    (fun heq hex ↦ (h4 heq hex).1) h5 hsol).2 hhom hne

/-- Combined non-homogeneous and homogeneous lower-order growth bounds for meromorphic solutions
to a pure linear difference equation with meromorphic coefficients across all indices
`k, l : Fin (n + 2)`. -/
theorem theorem_B {n : ℕ}
    {A : Fin (n + 2) → ℂ → ℂ} {c : Fin n → ℂ} {f : ℂ → ℂ} {k l : Fin (n + 2)}
    (hc0 : ∀ i, c i ≠ 0) (hc : Function.Injective c)
    (hA : ∀ j, Meromorphic (A j)) (h1_fin : lowerOrder (A l) < ⊤)
    (h1_k : lowerOrder (A k) ≤ lowerOrder (A l))
    (h1_j : ∀ j, j ≠ k → j ≠ l → nevanlinnaOrder (A j) ≤ lowerOrder (A l))
    (h2 : lowerOrder (A l) = lowerOrder (A k) → lowerType (A k) < lowerType (A l))
    (h3 : (∃ j, j ≠ l ∧ j ≠ k ∧ nevanlinnaOrder (A j) = lowerOrder (A l)) →
      (∑' j : {j : Fin (n + 2) // j ≠ l ∧ j ≠ k ∧ nevanlinnaOrder (A j) = lowerOrder (A l)},
        nevanlinnaType (A j)) < lowerType (A l) ∧ lowerType (A l) < ⊤)
    (h4 : lowerOrder (A l) = lowerOrder (A k) →
      (∃ j, j ≠ l ∧ j ≠ k ∧ nevanlinnaOrder (A j) = lowerOrder (A l)) →
      (∑' j : {j : Fin (n + 2) // j ≠ l ∧ j ≠ k ∧ nevanlinnaOrder (A j) = lowerOrder (A l)},
        nevanlinnaType (A j)) + lowerType (A k) < lowerType (A l) ∧ lowerType (A l) < ⊤)
    (h5 : poleConvergenceExponent (A l) < lowerOrder (A l))
    (hsol : IsMeroDiffSolution n A c f) :
    (¬ (A (Fin.last (n + 1)) =ᶠ[codiscrete ℂ] 0) → lowerOrder (A l) ≤ nevanlinnaOrder f) ∧
      (A (Fin.last (n + 1)) =ᶠ[codiscrete ℂ] 0 → ¬ (f =ᶠ[codiscrete ℂ] 0) →
        lowerOrder (A l) + 1 ≤ nevanlinnaOrder f) :=
  ⟨theorem_B_nonhomogeneous hc0 hc hA h1_fin h1_k h1_j h2 h3 h4 h5 hsol,
    theorem_B_homogeneous hc0 hc hA h1_fin h1_k h1_j h2 h3 h4 h5 hsol⟩

end Papers.arxiv_2106_00101
