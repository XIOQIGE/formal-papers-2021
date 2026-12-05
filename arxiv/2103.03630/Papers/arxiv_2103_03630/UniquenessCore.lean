module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, "Value distribution and
   uniqueness for q-difference of meromorphic functions Sharing Two Sets", arXiv:2103.03630,
   https://arxiv.org/abs/2103.03630. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_03630.SharingLemmas

import PaperLib.Analysis.Nevanlinna.RamifiedSecondMain
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.Order

/-!
# Case Analysis Core for Weighted Two-Set Uniqueness (`arXiv:2103.03630`)

Formalizes the shared Case 1 (`H ≢ 0`) and Case 2 (`H ≡ 0`, including the missing Subcase
2.2.2.2.2 `C ≠ 1`) reduction, plus the connectedness extraction lemma
`codiscrete_pow_eq_imp_const_mul`, used to prove Theorems 2.4, 2.5, and Remarks 2.3–2.4 of
Haldar (`arXiv:2103.03630v1`, `main.tex`, Section 4).

## Main declarations

* `Papers.arxiv_2103_03630.codiscrete_pow_eq_imp_const_mul`:
  from `g^n =ᶠ[codiscrete ℂ] h^n` with non-constant meromorphic `g`, extracts `t^n = 1` with
  `g =ᶠ[codiscrete ℂ] t * h`.
* `Papers.arxiv_2103_03630.uniqueness_of_sharesSet_weight`:
  unified weighted two-set uniqueness theorem covering `(m = 1, n ≥ 7)` and `(m ≥ 2, n ≥ 6)`.

## Source correspondence

Goutam Haldar, *Value distribution and uniqueness for q-difference of meromorphic functions
Sharing Two Sets*, `arXiv:2103.03630v1`, `main.tex`,
Section 4 (proofs of Theorems 2.4–2.5).

## Source notes

* In `main.tex:235`, the display `(n/2)(T(r, F) + T(r, G))` prints an extra factor `n` on the
  left-hand side (`F = (f / a₀)^n`, `G = (L_k / a₀)^n` already scale `T` by `n`); the proof here
  uses `(1/2)(T(r, F) + T(r, G)) = (n/2)(T(r, f) + T(r, L_k)) + O(1)`.
* In `main.tex:248`, `1 - α` appears where `1 - A` is meant (`A = α / δ`).
* In `main.tex:255`, the proof of Theorem 2.4 finishes at `C = 1` (Subcase 2.2.2.2.1) without
  treating `C ≠ 1` (Subcase 2.2.2.2.2); the missing subcase `C ≠ 1` is proved here via
  `F - (1 - C)⁻¹ = -(1 - C)⁻¹ * C * F * G` and the Second Main Theorem on `{0, (1 - C)⁻¹}`.
-/

public section

open Complex Filter Function MeromorphicOn Polynomial Set Topology ValueDistribution

namespace Papers.arxiv_2103_03630

/-! ### Private Growth, Counting, and Order-Transfer Helpers -/

section Helpers

private lemma meromorphicOrderAt_ne_top_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (z : ℂ) :
    meromorphicOrderAt f z ≠ ⊤ := fun htop ↦
  hne ⟨0, (hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩⟩

private lemma codiscrete_ne_const_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (c : ℂ) :
    ∀ᶠ z in codiscrete ℂ, f z - c ≠ 0 := by
  have hsub : Meromorphic (fun w ↦ f w - c) := hf.sub (Meromorphic.const c)
  refine hsub.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ htop ↦ ?_
  exact hne ⟨c, ((hsub.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp
    ⟨z, htop⟩).mono fun _ hz ↦ sub_eq_zero.mp hz⟩

private lemma codiscrete_ne_zero_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) : ∀ᶠ z in codiscrete ℂ, f z ≠ 0 :=
  (codiscrete_ne_const_of_not_const hf hne 0).mono fun _ hz ↦ by simpa using hz

private lemma codiscrete_linear_ne_zero {G : ℂ → ℂ} (hG : Meromorphic G)
    (hGnc : ¬ ∃ w : ℂ, G =ᶠ[codiscrete ℂ] fun _ ↦ w) {u v : ℂ} (huv : u ≠ 0 ∨ v ≠ 0) :
    ∀ᶠ z in codiscrete ℂ, u * G z + v ≠ 0 := by
  rcases eq_or_ne u 0 with rfl | hu
  · have hv : v ≠ 0 := huv.resolve_left (fun h ↦ h rfl)
    exact Eventually.of_forall fun z ↦ by simpa using hv
  · refine (codiscrete_ne_const_of_not_const hG hGnc (-v / u)).mono fun z hz ↦ ?_
    intro h0
    apply hz
    have : u * (G z - -v / u) = u * G z + v := by field_simp [hu]; ring
    rw [h0] at this
    exact (mul_eq_zero.mp this).resolve_left hu

private lemma meromorphicOrderAt_const_ne_zero {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    meromorphicOrderAt (fun _ : ℂ ↦ c) z = 0 := by
  rw [(analyticAt_const (v := c) (x := z)).meromorphicOrderAt_eq,
    (analyticAt_const (v := c) (x := z)).analyticOrderAt_eq_zero.mpr hc]
  rfl

private lemma meromorphicOrderAt_eq_zero_of_valueMultiplicity_zero {F : ℂ → ℂ}
    (hF : Meromorphic F) (hFnc : ¬ ∃ w : ℂ, F =ᶠ[codiscrete ℂ] fun _ ↦ w) {z : ℂ}
    (h0 : valueMultiplicity F 0 z = 0) (htop : valueMultiplicity F ⊤ z = 0) :
    meromorphicOrderAt F z = 0 := by
  have hnt := meromorphicOrderAt_ne_top_of_not_const hF hFnc z
  have hz0 := valueMultiplicity_zero F z
  have hzt := valueMultiplicity_top F z
  rw [divisor_apply hF.meromorphicOn (mem_univ z)] at hz0 hzt
  lift meromorphicOrderAt F z to ℤ using hnt with d hd
  rw [WithTop.untop₀_coe] at hz0 hzt
  have hd0 : d = 0 := by omega
  subst hd0
  rfl

private lemma truncatedLogCounting_top_le_characteristic {f : ℂ → ℂ} {r : ℝ}
    (hr : 1 ≤ r) :
    truncatedLogCounting f ⊤ r ≤ characteristic f ⊤ r := by
  have h1 := truncatedLogCounting_le (f := f) (a := ⊤) hr
  have hp : 0 ≤ proximity f ⊤ r := proximity_nonneg (f := f) (a := ⊤) r
  have hchar : characteristic f ⊤ r = proximity f ⊤ r + logCounting f ⊤ r := rfl
  linarith

private lemma exists_const_logCounting_coe_le_characteristic {f : ℂ → ℂ}
    (hf : Meromorphic f) (b : ℂ) :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r → logCounting f b r ≤ characteristic f ⊤ r + C := by
  set K : ℝ := (Real.posLog ‖b‖ + Real.log 2) +
    max |Real.log ‖f 0 - b‖| |Real.log ‖meromorphicTrailingCoeffAt (fun z ↦ f z - b) 0‖|
  have hK : 0 ≤ K := by
    have := Real.posLog_nonneg (x := ‖b‖)
    have := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
    have := le_max_left |Real.log ‖f 0 - b‖|
      |Real.log ‖meromorphicTrailingCoeffAt (fun z ↦ f z - b) 0‖|
    linarith [abs_nonneg (Real.log ‖f 0 - b‖)]
  refine ⟨K, hK, fun r hr1 ↦ ?_⟩
  have h2 : logCounting f b r ≤ characteristic (fun z ↦ f z - b)⁻¹ ⊤ r := by
    have hp0 : 0 ≤ proximity (fun z ↦ f z - b)⁻¹ ⊤ r :=
      proximity_nonneg (f := (fun z ↦ f z - b)⁻¹) (a := ⊤) r
    have hlog : logCounting (fun z ↦ f z - b)⁻¹ ⊤ r = logCounting f b r := by
      rw [logCounting_inv, logCounting_coe_eq_logCounting_sub_const_zero]
      rfl
    change logCounting f b r ≤ proximity (fun z ↦ f z - b)⁻¹ ⊤ r +
      logCounting (fun z ↦ f z - b)⁻¹ ⊤ r
    rw [hlog]
    linarith
  have h3 := (abs_le.mp (characteristic_sub_characteristic_inv_le
    (hf.fun_sub (Meromorphic.const b)) (R := r))).1
  have h4 := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le (a₀ := b) (r := r)
    hf)).1
  dsimp only [K]
  linarith

private lemma exists_const_truncatedLogCounting_coe_le_characteristic {f : ℂ → ℂ}
    (hf : Meromorphic f) (b : ℂ) :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r → truncatedLogCounting f b r ≤ characteristic f ⊤ r + C := by
  obtain ⟨C, hC0, hC⟩ := exists_const_logCounting_coe_le_characteristic hf b
  refine ⟨C, hC0, fun r hr1 ↦ ?_⟩
  exact (truncatedLogCounting_le (f := f) (a := (b : WithTop ℂ)) hr1).trans (hC r hr1)

private lemma restrictedTruncatedLogCounting_top_one_le_eq (f : ℂ → ℂ) (r : ℝ) :
    restrictedTruncatedLogCounting f ⊤ (1 ≤ ·) r = truncatedLogCounting f ⊤ r := by
  rw [restrictedTruncatedLogCounting_def, ← logCounting_valueDivisor_truncate₁]
  refine congrFun (congrArg Function.locallyFinsuppWithin.logCounting ?_) r
  ext z
  have hnn : (0 : ℤ) ≤ valueDivisor f ⊤ z := valueDivisor_nonneg f ⊤ z
  classical
  simp only [Function.locallyFinsuppWithin.truncate_apply, filterDivisor_apply]
  split_ifs with h1 <;> omega

private lemma truncatedLogCounting_eq_zero_of_valueMultiplicity_zero {F : ℂ → ℂ}
    {b : WithTop ℂ} (h0 : ∀ z : ℂ, valueMultiplicity F b z = 0) (r : ℝ) :
    truncatedLogCounting F b r = 0 := by
  rw [← logCounting_valueDivisor_truncate₁]
  have hdiv : (valueDivisor F b).truncate₁ = 0 := by
    ext z
    have hz := natCast_valueMultiplicity F b z
    rw [h0 z] at hz
    simp only [Function.locallyFinsuppWithin.truncate_apply,
      Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]
    omega
  rw [hdiv, map_zero, Pi.zero_apply]

private lemma truncatedLogCounting_le_of_valueMultiplicity_le {F G : ℂ → ℂ}
    {a b : WithTop ℂ} (hle : ∀ z : ℂ, valueMultiplicity F a z ≤ valueMultiplicity G b z)
    {r : ℝ} (hr : 1 ≤ r) :
    truncatedLogCounting F a r ≤ truncatedLogCounting G b r := by
  rw [← logCounting_valueDivisor_truncate₁, ← logCounting_valueDivisor_truncate₁]
  refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr
  simp only [Function.locallyFinsuppWithin.truncate_apply]
  have h1 := natCast_valueMultiplicity F a z
  have h2 := natCast_valueMultiplicity G b z
  have hz := hle z
  omega

private lemma not_const_linearQDiff_of_sharesSet {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) {k n : ℕ} (hn : 3 ≤ n)
    {a q c : ℕ → ℂ} {a₀ : ℂ} (ha₀ : a₀ ≠ 0) {w : ℕ∞}
    (hS1 : SharesSetWithWeight f (linearQDiff k a q c f) (rootSetTop a₀ n) w) :
    ¬ ∃ c₀ : ℂ, linearQDiff k a q c f =ᶠ[codiscrete ℂ] fun _ ↦ c₀ := by
  rintro ⟨c₀, hc₀⟩
  have hL0 : ∀ b : ℂ, ∀ z : ℂ, valueMultiplicity (linearQDiff k a q c f) b z = 0 := by
    intro b z
    rw [valueMultiplicity_congr_codiscrete hc₀ (b : WithTop ℂ) z, valueMultiplicity_coe,
      divisor_apply (Meromorphic.const (c₀ - b)).meromorphicOn (mem_univ z)]
    by_cases hcb : c₀ - b = 0
    · have hord : meromorphicOrderAt (fun _ : ℂ ↦ c₀ - b) z = ⊤ := by
        rw [meromorphicOrderAt_eq_top_iff]; exact Eventually.of_forall fun _ ↦ hcb
      rw [hord]; simp
    · rw [meromorphicOrderAt_const_ne_zero hcb z]; simp
  have hf0 : ∀ b ∈ rootSet a₀ n, ∀ z : ℂ, valueMultiplicity f b z = 0 := by
    intro b hb z
    have hIM := (sharesSetWithWeight_def _ _ _ _).mp
      (hS1.mono (bot_le : (0 : ℕ∞) ≤ w)) z
    rw [rootSetTop_def] at hIM
    rw [Finset.sum_image (fun _ _ _ _ h ↦ WithTop.coe_injective h)] at hIM
    rw [Finset.sum_image (fun _ _ _ _ h ↦ WithTop.coe_injective h)] at hIM
    rw [show (⊥ : ℕ∞) = 0 from rfl, Finset.sum_eq_zero (fun x _ ↦ hL0 x z),
      truncatedWeight_zero_left, truncatedWeight_zero_right] at hIM
    have hsum0 : ∑ x ∈ rootSet a₀ n, valueMultiplicity f x z = 0 := by omega
    exact (Finset.sum_eq_zero_iff.mp hsum0) b hb
  have htr0 : ∀ b ∈ rootSet a₀ n, ∀ r : ℝ, truncatedLogCounting f b r = 0 :=
    fun b hb r ↦ truncatedLogCounting_eq_zero_of_valueMultiplicity_zero (hf0 b hb) r
  have hcard : (rootSet a₀ n).card = n := card_rootSet ha₀ (by omega)
  have hne : (rootSet a₀ n).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨S, hS, hSMT⟩ := ramified_second_main_theorem hf hfnc (rootSet a₀ n) hne
  have hbd : ∀ᶠ r in atTop, ((n : ℝ) - 2) * characteristic f ⊤ r ≤ S r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hSMT] with r hr1 hr_SMT
    rw [hcard] at hr_SMT
    have hsum_0 : ∑ b ∈ rootSet a₀ n, truncatedLogCounting f (b : WithTop ℂ) r = 0 :=
      Finset.sum_eq_zero fun b hb ↦ htr0 b hb r
    have htop := truncatedLogCounting_top_le_characteristic (f := f) hr1
    have hram := ramificationTruncatedLogCounting_nonneg f (rootSet a₀ n) hr1
    rw [hsum_0] at hr_SMT
    linarith
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcontra : IsLogSmallError f (characteristic f ⊤) := by
    refine IsLogSmallError.of_abs_le ((eventually_ge_atTop (1 : ℝ)).and hbd |>.mono
      fun r ⟨hr1, hr_bd⟩ ↦ ?_) (hS.isLogSmallError.const_mul ((n : ℝ) - 2)⁻¹)
    rw [abs_of_nonneg (characteristic_nonneg hr1)]
    have hmul := mul_le_mul_of_nonneg_left hr_bd (inv_nonneg.mpr hn2.le)
    rw [← mul_assoc, inv_mul_cancel₀ hn2.ne', one_mul] at hmul
    exact hmul.trans (le_abs_self _)
  exact not_isLogSmallError_characteristic_of_not_const hf hfnc hcontra

private lemma contra_of_characteristic_le_isLogSmallError {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) {c : ℝ} (hc : 0 < c) {S : ℝ → ℝ}
    (hS : IsLogSmallError f S) (hbd : ∀ᶠ r in atTop, c * characteristic f ⊤ r ≤ S r) :
    False := by
  have hcontra : IsLogSmallError f (characteristic f ⊤) := by
    refine IsLogSmallError.of_abs_le ((eventually_ge_atTop (1 : ℝ)).and hbd |>.mono
      fun r ⟨hr1, hr_bd⟩ ↦ ?_) (hS.const_mul c⁻¹)
    rw [abs_of_nonneg (characteristic_nonneg hr1)]
    have hmul := mul_le_mul_of_nonneg_left hr_bd (inv_nonneg.mpr hc.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hmul
    exact hmul.trans (le_abs_self _)
  exact not_isLogSmallError_characteristic_of_not_const hf hfnc hcontra

end Helpers

/-! ### Case 1 (`H ≢ 0`) Contradiction -/

section Case1

private lemma case1_contradiction {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    (k m n : ℕ) (hm_spec : (m = 1 ∧ 7 ≤ n) ∨ (2 ≤ m ∧ 6 ≤ n))
    (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0)
    (hLnc : ¬ ∃ w : ℂ, linearQDiff k a q c f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    {a₀ : ℂ} (ha₀ : a₀ ≠ 0)
    (hS1 : SharesSetWithWeight f (linearQDiff k a q c f) (rootSetTop a₀ n) (m : ℕ∞))
    (hS2 : SharesSetWithWeight f (linearQDiff k a q c f) inftySet 0)
    (hH : ¬ (yiAuxH (fun z ↦ (f z / a₀) ^ n)
      (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) =ᶠ[codiscrete ℂ] 0)) : False := by
  have hn1 : 1 ≤ n := by rcases hm_spec with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  let L : ℂ → ℂ := linearQDiff k a q c f
  let F : ℂ → ℂ := fun z ↦ (f z / a₀) ^ n
  let G : ℂ → ℂ := fun z ↦ (L z / a₀) ^ n
  have hLm : Meromorphic L := meromorphic_linearQDiff hf k a q c hq
  have hFm : Meromorphic F := fun z ↦ ((hf.div (Meromorphic.const a₀)) z).pow n
  have hGm : Meromorphic G := fun z ↦ ((hLm.div (Meromorphic.const a₀)) z).pow n
  have hFnc := not_eventuallyEq_const_pow_div hf hfnc ha₀ hn1
  have hGnc := not_eventuallyEq_const_pow_div hLm hLnc ha₀ hn1
  have h1 : SharesValueWithWeight F G 1 (m : ℕ∞) :=
    (sharesSet_S1_iff hf hLm hfnc hLnc ha₀ hn1 (m : ℕ∞)).mp hS1
  have hinf_fL : SharesValueWithWeight f L ⊤ 0 := (sharesSet_S2_iff f L 0).mp hS2
  have hinf : SharesValueIM F G ⊤ :=
    (sharesValueIM_pow_div_top_iff hf hLm ha₀ hn1).mpr hinf_fL.to_IM
  have hV : ¬ (yiAuxV F G =ᶠ[codiscrete ℂ] 0) := by
    intro hV0
    have hFG := lemma2_10 hf hfnc hord k a q c hq hLnc ha₀ hn1 hinf hV0
    have hH0 : yiAuxH F G =ᶠ[codiscrete ℂ] 0 := by
      refine (yiAuxH_congr_codiscrete hFG EventuallyEq.rfl).trans
        (Eventually.of_forall fun z ↦ ?_)
      rw [yiAuxH_def, Pi.zero_apply]
      ring
    exact hH hH0
  obtain ⟨SF, hSF, hSMT_F⟩ :=
    ramified_second_main_theorem hFm hFnc ({0, 1} : Finset ℂ) (by simp)
  obtain ⟨SG, hSG, hSMT_G⟩ :=
    ramified_second_main_theorem hGm hGnc ({0, 1} : Finset ℂ) (by simp)
  obtain ⟨S25, hS25, h25⟩ := lemma2_5_isLogSmallError hf hfnc hord k a q c hq hLnc ha₀ hn1 hH
  obtain ⟨S27, hS27, h27⟩ := lemma2_7 hf hfnc hord k a q c hq hLnc ha₀ hn1 m h1 hinf
  obtain ⟨S29, hS29, h29⟩ := lemma2_9 hf hfnc hord k 0 m n hn1 a q c hq hLnc ha₀ hV h1 hinf_fL
  obtain ⟨CF1, _, hCF1⟩ := exists_const_logCounting_coe_le_characteristic hFm 1
  obtain ⟨CG1, _, hCG1⟩ := exists_const_logCounting_coe_le_characteristic hGm 1
  obtain ⟨CF0, _, hCF0⟩ := exists_const_truncatedLogCounting_coe_le_characteristic hf 0
  obtain ⟨CL0, _, hCL0⟩ := exists_const_truncatedLogCounting_coe_le_characteristic hLm 0
  have hO_F := characteristic_pow_div hf ha₀ n
  have hO_L := characteristic_pow_div hLm ha₀ n
  have hSF_log : IsLogSmallError f SF :=
    (isSmallError_of_isSmallError_pow_div hf hfnc ha₀ hSF).isLogSmallError
  have hSG_log : IsLogSmallError f SG :=
    isLogSmallError_of_isSmallError_pow_div_linearQDiff hf hfnc hord k a q c hq hLnc ha₀ n hSG
  have hO_F_log :
      IsLogSmallError f (fun r ↦ (n : ℝ) * characteristic f ⊤ r - characteristic F ⊤ r) :=
    (IsLogSmallError.of_isBigO_one_of_not_const hf hfnc hO_F).neg.congr_eventually
      (Eventually.of_forall fun r ↦ by dsimp only [F]; ring)
  have hO_L_log :
      IsLogSmallError f (fun r ↦ (n : ℝ) * characteristic L ⊤ r - characteristic G ⊤ r) :=
    (lemma2_6 hf hfnc hord k a q c hq
      (IsLogSmallError.of_isBigO_one_of_not_const hLm hLnc hO_L)).neg.congr_eventually
      (Eventually.of_forall fun r ↦ by dsimp only [G, L]; ring)
  let baseErr : ℝ → ℝ := fun r ↦
    SF r + SG r + (1 / 2 : ℝ) * (CF1 + CG1) + S25 r +
      (1 / 2 : ℝ) * (((n : ℝ) * characteristic f ⊤ r - characteristic F ⊤ r) +
        ((n : ℝ) * characteristic L ⊤ r - characteristic G ⊤ r))
  have hBaseErr : IsLogSmallError f baseErr :=
    ((((hSF_log.add hSG_log).add
      (IsLogSmallError.of_const_of_not_const hf hfnc ((1 / 2 : ℝ) * (CF1 + CG1)))).add
      hS25).add ((hO_F_log.add hO_L_log).const_mul (1 / 2 : ℝ)))
  have hMain : ∀ᶠ r in atTop,
      ((n : ℝ) / 2) * (characteristic f ⊤ r + characteristic L ⊤ r) ≤
        2 * (truncatedLogCounting f 0 r + truncatedLogCounting L 0 r) +
          3 * truncatedLogCounting f ⊤ r -
          ((m : ℝ) - 3 / 2) * sharedDiffLogCounting F G 1 r + baseErr r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hSMT_F, hSMT_G, h25] with
      r hr1 hrF hrG hr25
    have hcard : (({0, 1} : Finset ℂ).card : ℝ) = 2 := by
      rw [Finset.card_pair zero_ne_one]; norm_num
    rw [hcard, Finset.sum_pair zero_ne_one, WithTop.coe_zero, WithTop.coe_one] at hrF hrG
    have h13 := lemma2_13 h1 hr1
    have h14 := lemma2_14 hf hfnc k a q c hq hLnc ha₀ hn1 h1.to_IM hinf hr1
    have hcF1 := hCF1 r hr1
    have hcG1 := hCG1 r hr1
    rw [WithTop.coe_one] at hcF1 hcG1
    have hresF := restrictedTruncatedLogCounting_le_truncatedLogCounting F 0 (2 ≤ ·) hr1
    have hresG := restrictedTruncatedLogCounting_le_truncatedLogCounting G 0 (2 ≤ ·) hr1
    have hshTop := sharedDiffLogCounting_le_truncatedLogCounting F G ⊤ hr1
    have htop_eq : truncatedLogCounting G ⊤ r = truncatedLogCounting F ⊤ r :=
      congrFun hinf.truncatedLogCounting_eq.symm r
    have hFtop : truncatedLogCounting F ⊤ r = truncatedLogCounting f ⊤ r :=
      congrFun (truncatedLogCounting_pow_div_top hf ha₀ hn1) r
    have hFzero : truncatedLogCounting F 0 r = truncatedLogCounting f 0 r :=
      congrFun (truncatedLogCounting_pow_div_zero hf ha₀ hn1) r
    have hGzero : truncatedLogCounting G 0 r = truncatedLogCounting L 0 r :=
      congrFun (truncatedLogCounting_pow_div_zero hLm ha₀ hn1) r
    dsimp only [F, G, L, baseErr] at *
    linarith
  have h29' : ∀ᶠ r in atTop,
      ((n : ℝ) - 1) * truncatedLogCounting f ⊤ r ≤
        truncatedLogCounting f 0 r + truncatedLogCounting L 0 r +
          sharedDiffLogCounting F G 1 r + S29 r := by
    refine h29.mono fun r hr ↦ ?_
    have hcast : ((n * 0 + n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : n * 0 + n - 1 = n - 1 := by omega
      rw [this, Nat.cast_sub hn1, Nat.cast_one]
    have hpred : (fun x : ℕ ↦ 0 + 1 ≤ x) = (1 ≤ ·) := by ext x; simp
    rw [hcast, hpred, restrictedTruncatedLogCounting_top_one_le_eq] at hr
    exact hr
  rcases hm_spec with ⟨rfl, hn7⟩ | ⟨hm2, hn6⟩
  · let S_tot : ℝ → ℝ := fun r ↦
      baseErr r + (1 / 2 : ℝ) * S27 r + (7 / 10 : ℝ) * (S27 r + S29 r) +
        (33 / 10 : ℝ) * (CF0 + CL0)
    have hS_tot : IsLogSmallError f S_tot :=
      (((hBaseErr.add (hS27.const_mul (1 / 2 : ℝ))).add
        ((hS27.add hS29).const_mul (7 / 10 : ℝ))).add
        (IsLogSmallError.of_const_of_not_const hf hfnc ((33 / 10 : ℝ) * (CF0 + CL0))))
    have hbound : ∀ᶠ r in atTop, (1 / 5 : ℝ) * characteristic f ⊤ r ≤ S_tot r := by
      filter_upwards [eventually_ge_atTop (1 : ℝ), hMain, h27, h29'] with
        r hr1 hrMain hr27 hr29
      have hTf_nn : 0 ≤ characteristic f ⊤ r := characteristic_nonneg hr1
      have hTL_nn : 0 ≤ characteristic L ⊤ r := characteristic_nonneg hr1
      have hNf_top_nn : 0 ≤ truncatedLogCounting f ⊤ r := truncatedLogCounting_nonneg hr1
      have hCF0_r := hCF0 r hr1
      have hCL0_r := hCL0 r hr1
      rw [WithTop.coe_zero] at hCF0_r hCL0_r
      have hn_real : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn7
      have hn_char : (7 / 2 : ℝ) * (characteristic f ⊤ r + characteristic L ⊤ r) ≤
          ((n : ℝ) / 2) * (characteristic f ⊤ r + characteristic L ⊤ r) := by nlinarith
      have hn_top : (5 : ℝ) * truncatedLogCounting f ⊤ r ≤
          ((n : ℝ) - 2) * truncatedLogCounting f ⊤ r := by nlinarith
      have hrMain1 : ((n : ℝ) / 2) * (characteristic f ⊤ r + characteristic L ⊤ r) ≤
          2 * (truncatedLogCounting f 0 r + truncatedLogCounting L 0 r) +
            3 * truncatedLogCounting f ⊤ r +
            (1 / 2 : ℝ) * sharedDiffLogCounting F G 1 r + baseErr r := by
        change ((n : ℝ) / 2) * (characteristic f ⊤ r + characteristic L ⊤ r) ≤
            2 * (truncatedLogCounting f 0 r + truncatedLogCounting L 0 r) +
              3 * truncatedLogCounting f ⊤ r -
              (((1 : ℕ) : ℝ) - 3 / 2) * sharedDiffLogCounting F G 1 r + baseErr r at hrMain
        have hcoeff : -((((1 : ℕ) : ℝ)) - 3 / 2) = (1 / 2 : ℝ) := by norm_num
        linarith
      have hr27_1 : sharedDiffLogCounting F G 1 r ≤
          (1 / 2 : ℝ) * (truncatedLogCounting f 0 r + truncatedLogCounting L 0 r) +
            truncatedLogCounting f ⊤ r + S27 r := by
        change sharedDiffLogCounting F G 1 r ≤
            (1 / (((1 : ℕ) : ℝ) + 1)) *
              (truncatedLogCounting f 0 r + truncatedLogCounting L 0 r) +
              (2 / (((1 : ℕ) : ℝ) + 1)) * truncatedLogCounting f ⊤ r + S27 r at hr27
        have h1 : (1 : ℝ) / (((1 : ℕ) : ℝ) + 1) = 1 / 2 := by norm_num
        have h2 : (2 : ℝ) / (((1 : ℕ) : ℝ) + 1) = 1 := by norm_num
        rw [h1, h2, one_mul] at hr27
        exact hr27
      have hr29_1 : ((n : ℝ) - 1) * truncatedLogCounting f ⊤ r ≤
          truncatedLogCounting f 0 r + truncatedLogCounting L 0 r +
            sharedDiffLogCounting F G 1 r + S29 r := hr29
      dsimp only [S_tot]
      linarith
    exact contra_of_characteristic_le_isLogSmallError hf hfnc (by norm_num) hS_tot hbound
  · let S_tot : ℝ → ℝ := fun r ↦
      baseErr r + (9 / 13 : ℝ) * (S27 r + S29 r) + (38 / 13 : ℝ) * (CF0 + CL0)
    have hS_tot : IsLogSmallError f S_tot :=
      ((hBaseErr.add ((hS27.add hS29).const_mul (9 / 13 : ℝ))).add
        (IsLogSmallError.of_const_of_not_const hf hfnc ((38 / 13 : ℝ) * (CF0 + CL0))))
    have hbound : ∀ᶠ r in atTop, (1 / 13 : ℝ) * characteristic f ⊤ r ≤ S_tot r := by
      filter_upwards [eventually_ge_atTop (1 : ℝ), hMain, h27, h29'] with
        r hr1 hrMain hr27 hr29
      have hTf_nn : 0 ≤ characteristic f ⊤ r := characteristic_nonneg hr1
      have hTL_nn : 0 ≤ characteristic L ⊤ r := characteristic_nonneg hr1
      have hNf_top_nn : 0 ≤ truncatedLogCounting f ⊤ r := truncatedLogCounting_nonneg hr1
      have hNf0_nn : 0 ≤ truncatedLogCounting f 0 r := truncatedLogCounting_nonneg hr1
      have hNL0_nn : 0 ≤ truncatedLogCounting L 0 r := truncatedLogCounting_nonneg hr1
      have hdiff_nn : 0 ≤ sharedDiffLogCounting F G 1 r :=
        sharedDiffLogCounting_nonneg F G 1 hr1
      have hCF0_r := hCF0 r hr1
      have hCL0_r := hCL0 r hr1
      rw [WithTop.coe_zero] at hCF0_r hCL0_r
      have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have hm_drop : 0 ≤ ((m : ℝ) - 3 / 2) * sharedDiffLogCounting F G 1 r :=
        mul_nonneg (by linarith) hdiff_nn
      have hm1_ge : (3 : ℝ) ≤ (m : ℝ) + 1 := by linarith
      have hinv1 : 1 / ((m : ℝ) + 1) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) hm1_ge
      have hinv2 : 2 / ((m : ℝ) + 1) ≤ 2 / 3 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 3)]
        linarith
      have h27' : sharedDiffLogCounting F G 1 r ≤
          (1 / 3 : ℝ) * (truncatedLogCounting f 0 r + truncatedLogCounting L 0 r) +
            (2 / 3 : ℝ) * truncatedLogCounting f ⊤ r + S27 r := by
        change sharedDiffLogCounting F G 1 r ≤
            (1 / ((m : ℝ) + 1)) * (truncatedLogCounting f 0 r + truncatedLogCounting L 0 r) +
              (2 / ((m : ℝ) + 1)) * truncatedLogCounting f ⊤ r + S27 r at hr27
        have ht1 :
            (1 / ((m : ℝ) + 1)) * (truncatedLogCounting f 0 r + truncatedLogCounting L 0 r) ≤
              (1 / 3 : ℝ) * (truncatedLogCounting f 0 r + truncatedLogCounting L 0 r) :=
          mul_le_mul_of_nonneg_right hinv1 (add_nonneg hNf0_nn hNL0_nn)
        have ht2 : (2 / ((m : ℝ) + 1)) * truncatedLogCounting f ⊤ r ≤
            (2 / 3 : ℝ) * truncatedLogCounting f ⊤ r :=
          mul_le_mul_of_nonneg_right hinv2 hNf_top_nn
        linarith
      have hn_real : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
      have hn_char : (3 : ℝ) * (characteristic f ⊤ r + characteristic L ⊤ r) ≤
          ((n : ℝ) / 2) * (characteristic f ⊤ r + characteristic L ⊤ r) := by nlinarith
      have hn_top : (13 / 3 : ℝ) * truncatedLogCounting f ⊤ r ≤
          ((n : ℝ) - 5 / 3) * truncatedLogCounting f ⊤ r := by nlinarith
      have hr29_1 : ((n : ℝ) - 1) * truncatedLogCounting f ⊤ r ≤
          truncatedLogCounting f 0 r + truncatedLogCounting L 0 r +
            sharedDiffLogCounting F G 1 r + S29 r := hr29
      dsimp only [S_tot]
      linarith
    exact contra_of_characteristic_le_isLogSmallError hf hfnc (by norm_num) hS_tot hbound

end Case1

/-! ### Connectedness Extraction (`g^n = h^n → g = t * h`) and Case 2 (`H ≡ 0`) -/

section Case2

private lemma tendsto_nhdsNE_of_valueMultiplicity_pos {H : ℂ → ℂ} (hH : Meromorphic H)
    (hHnc : ¬ ∃ w : ℂ, H =ᶠ[codiscrete ℂ] fun _ ↦ w) {b z₀ : ℂ}
    (hb : 0 < valueMultiplicity H b z₀) :
    Tendsto H (𝓝[≠] z₀) (𝓝 b) := by
  have hHm : Meromorphic (fun w ↦ H w - b) := hH.sub (Meromorphic.const b)
  have hntop : meromorphicOrderAt (fun w ↦ H w - b) z₀ ≠ ⊤ := fun htop ↦
    hHnc ⟨b, ((hHm.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z₀, htop⟩).mono
      fun _ hw ↦ sub_eq_zero.mp hw⟩
  have hdiv := valueMultiplicity_coe H b z₀
  rw [divisor_apply hHm.meromorphicOn (mem_univ z₀)] at hdiv
  lift meromorphicOrderAt (fun w ↦ H w - b) z₀ to ℤ using hntop with d hd
  have hd_pos : 0 < d := by
    rw [WithTop.untop₀_coe] at hdiv
    omega
  obtain ⟨k, hk_eq⟩ := Int.eq_ofNat_of_zero_le hd_pos.le
  have hk_pos : 1 ≤ k := by omega
  subst hk_eq
  obtain ⟨u, hua, _, hueq⟩ := (meromorphicOrderAt_eq_int_iff (hHm z₀)).mp hd.symm
  have heq_nhds : H =ᶠ[𝓝[≠] z₀] fun w ↦ (w - z₀) ^ k * u w + b :=
    hueq.mono fun w hw ↦ by
      simp only [zpow_natCast, smul_eq_mul] at hw
      linear_combination hw
  have hcont : ContinuousAt (fun w ↦ (w - z₀) ^ k * u w + b) z₀ :=
    (((continuousAt_id.sub continuousAt_const).pow k).mul hua.continuousAt).add
      continuousAt_const
  have hval : (z₀ - z₀) ^ k * u z₀ + b = b := by
    simp [sub_self, zero_pow (by omega : k ≠ 0)]
  have ht := hcont.continuousWithinAt.tendsto.congr' heq_nhds.symm
  rwa [hval] at ht

private lemma characteristic_le_of_codiscrete_linear {F G : ℂ → ℂ} (hFm : Meromorphic F)
    {u v : ℂ} (heq : G =ᶠ[codiscrete ℂ] fun w ↦ u * (F w - v)) :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r → characteristic G ⊤ r ≤ characteristic F ⊤ r + C := by
  set C : ℝ := Real.posLog ‖u‖ + (Real.posLog ‖v‖ + Real.log 2)
  have hC : 0 ≤ C := add_nonneg Real.posLog_nonneg
    (add_nonneg Real.posLog_nonneg (Real.log_nonneg one_le_two))
  refine ⟨C, hC, fun r hr1 ↦ ?_⟩
  rw [characteristic_congr_codiscrete heq (by linarith)]
  have hmul := characteristic_mul_top_le_add (Meromorphic.const u)
    (hFm.sub (Meromorphic.const v)) hr1
  have hc : characteristic (fun _ ↦ u) ⊤ r = Real.posLog ‖u‖ :=
    congrFun characteristic_const r
  change characteristic (fun w ↦ u * (F w - v)) ⊤ r ≤
    characteristic (fun _ ↦ u) ⊤ r + characteristic (fun w ↦ F w - v) ⊤ r at hmul
  rw [hc] at hmul
  have hsh := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le (a₀ := v) (r := r)
    hFm)).1
  change -(Real.posLog ‖v‖ + Real.log 2) ≤
    characteristic F ⊤ r - characteristic (fun w ↦ F w - v) ⊤ r at hsh
  dsimp only [C]
  linarith

private lemma characteristic_le_of_codiscrete_inv_linear {F G : ℂ → ℂ} (hFm : Meromorphic F)
    {u v : ℂ} (heq : G =ᶠ[codiscrete ℂ] fun w ↦ u * ((F w)⁻¹ - v)) :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r → characteristic G ⊤ r ≤ characteristic F ⊤ r + C := by
  obtain ⟨C₀, hC₀, hle⟩ :=
    characteristic_le_of_codiscrete_linear hFm.inv heq
  set K : ℝ := max |Real.log ‖F 0‖| |Real.log ‖meromorphicTrailingCoeffAt F 0‖|
  refine ⟨C₀ + K, add_nonneg hC₀ ((abs_nonneg _).trans (le_max_left _ _)), fun r hr1 ↦ ?_⟩
  have h1 := hle r hr1
  have h2 := (abs_le.mp (characteristic_sub_characteristic_inv_le hFm (R := r))).1
  dsimp only [K]
  linarith

private lemma characteristic_sub_le_characteristic_of_pow_div {f L : ℂ → ℂ} (hf : Meromorphic f)
    (hLm : Meromorphic L) {a₀ : ℂ} (ha₀ : a₀ ≠ 0) {n : ℕ} (hn : 1 ≤ n) {C : ℝ}
    (hle : ∀ r : ℝ, 1 ≤ r →
      characteristic (fun z ↦ (L z / a₀) ^ n) ⊤ r ≤
        characteristic (fun z ↦ (f z / a₀) ^ n) ⊤ r + C) :
    ∃ C' ≥ 0, ∀ r : ℝ, 1 ≤ r → characteristic L ⊤ r ≤ characteristic f ⊤ r + C' := by
  obtain ⟨C₁, hC₁⟩ := (characteristic_pow_div hf ha₀ n).bound
  obtain ⟨C₂, hC₂⟩ := (characteristic_pow_div hLm ha₀ n).bound
  obtain ⟨R₁, hR₁⟩ := hC₁.exists_forall_of_atTop
  obtain ⟨R₂, hR₂⟩ := hC₂.exists_forall_of_atTop
  set R₀ : ℝ := max (max R₁ R₂) 1
  have hR₀_ge1 : 1 ≤ R₀ := le_max_right _ 1
  have hR₀_pos : 0 < R₀ := by linarith
  have hR₁_le : R₁ ≤ R₀ := (le_max_left R₁ R₂).trans (le_max_left _ 1)
  have hR₂_le : R₂ ≤ R₀ := (le_max_right R₁ R₂).trans (le_max_left _ 1)
  set K₀ : ℝ := max C 0 + max C₁ 0 + max C₂ 0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set C' : ℝ := max (K₀ / (n : ℝ)) (characteristic L ⊤ R₀)
  refine ⟨C', (characteristic_nonneg hR₀_ge1).trans (le_max_right _ _), fun r hr1 ↦ ?_⟩
  by_cases hr_le : r ≤ R₀
  · have hmono : characteristic L ⊤ r ≤ characteristic L ⊤ R₀ :=
      characteristic_monotoneOn hLm (by linarith : (0 : ℝ) < r) hR₀_pos hr_le
    have hTf_nn : 0 ≤ characteristic f ⊤ r := characteristic_nonneg hr1
    exact hmono.trans ((le_max_right (K₀ / (n : ℝ)) _).trans (le_add_of_nonneg_left hTf_nn))
  · push Not at hr_le
    have hrR₁ := hR₁ r (hR₁_le.trans hr_le.le)
    have hrR₂ := hR₂ r (hR₂_le.trans hr_le.le)
    simp only [Real.norm_eq_abs, Pi.one_apply, norm_one, mul_one] at hrR₁ hrR₂
    have h1 := (abs_le.mp hrR₁).2
    have h2 := (abs_le.mp hrR₂).1
    have h3 := hle r hr1
    have hK : (n : ℝ) * characteristic L ⊤ r ≤ (n : ℝ) * characteristic f ⊤ r + K₀ := by
      have hc1 : C₁ ≤ max C₁ 0 := le_max_left _ _
      have hc2 : C₂ ≤ max C₂ 0 := le_max_left _ _
      have hc : C ≤ max C 0 := le_max_left _ _
      dsimp only [K₀]
      linarith
    have hdiv := div_le_div_of_nonneg_right hK hn_pos.le
    rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne', mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv
    exact hdiv.trans (add_le_add_right (le_max_left _ (characteristic L ⊤ R₀)) _)

private lemma contra_of_pow_div_two_targets {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) {a₀ : ℂ} (ha₀ : a₀ ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) {b : ℂ} (hb : b ≠ 0) {c : ℝ} (hc : c < (n : ℝ))
    {S₀ : ℝ → ℝ} (hS₀ : IsLogSmallError f S₀)
    (hle : ∀ᶠ r in atTop,
      truncatedLogCounting (fun z ↦ (f z / a₀) ^ n) ⊤ r +
        truncatedLogCounting (fun z ↦ (f z / a₀) ^ n) 0 r +
        truncatedLogCounting (fun z ↦ (f z / a₀) ^ n) b r ≤
          c * characteristic f ⊤ r + S₀ r) : False := by
  let F : ℂ → ℂ := fun z ↦ (f z / a₀) ^ n
  have hFm : Meromorphic F := fun z ↦ ((hf.div (Meromorphic.const a₀)) z).pow n
  have hFnc := not_eventuallyEq_const_pow_div hf hfnc ha₀ hn
  obtain ⟨SF, hSF, hSMT⟩ :=
    ramified_second_main_theorem hFm hFnc ({0, b} : Finset ℂ) (by simp)
  have hSF_log : IsLogSmallError f SF :=
    (isSmallError_of_isSmallError_pow_div hf hfnc ha₀ hSF).isLogSmallError
  have hO_F_log :
      IsLogSmallError f (fun r ↦ (n : ℝ) * characteristic f ⊤ r - characteristic F ⊤ r) :=
    (IsLogSmallError.of_isBigO_one_of_not_const hf hfnc
      (characteristic_pow_div hf ha₀ n)).neg.congr_eventually
      (Eventually.of_forall fun r ↦ by dsimp only [F]; ring)
  let S_tot : ℝ → ℝ :=
    fun r ↦ S₀ r + SF r + ((n : ℝ) * characteristic f ⊤ r - characteristic F ⊤ r)
  have hS_tot : IsLogSmallError f S_tot := (hS₀.add hSF_log).add hO_F_log
  have hbd : ∀ᶠ r in atTop, ((n : ℝ) - c) * characteristic f ⊤ r ≤ S_tot r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hSMT, hle] with r hr1 hr_SMT hr_le
    have hcard : (({0, b} : Finset ℂ).card : ℝ) = 2 := by
      rw [Finset.card_pair hb.symm]; norm_num
    rw [hcard, Finset.sum_pair hb.symm, WithTop.coe_zero] at hr_SMT
    have hram : 0 ≤ ramificationTruncatedLogCounting F {0, b} r :=
      ramificationTruncatedLogCounting_nonneg F {0, b} hr1
    dsimp only [F, S_tot] at *
    linarith
  exact contra_of_characteristic_le_isLogSmallError hf hfnc (sub_pos.mpr hc) hS_tot hbd

private lemma case2_contradiction_or_pow_eq {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    (k n : ℕ) (hn6 : 6 ≤ n) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0)
    (hLnc : ¬ ∃ w : ℂ, linearQDiff k a q c f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    {a₀ : ℂ} (ha₀ : a₀ ≠ 0)
    (hinf_fL : SharesValueWithWeight f (linearQDiff k a q c f) ⊤ 0)
    (hH : yiAuxH (fun z ↦ (f z / a₀) ^ n)
      (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) =ᶠ[codiscrete ℂ] 0) :
    (fun z ↦ (f z / a₀) ^ n) =ᶠ[codiscrete ℂ]
      fun z ↦ (linearQDiff k a q c f z / a₀) ^ n := by
  have hn1 : 1 ≤ n := by omega
  let L : ℂ → ℂ := linearQDiff k a q c f
  let F : ℂ → ℂ := fun z ↦ (f z / a₀) ^ n
  let G : ℂ → ℂ := fun z ↦ (L z / a₀) ^ n
  have hLm : Meromorphic L := meromorphic_linearQDiff hf k a q c hq
  have hFm : Meromorphic F := fun z ↦ ((hf.div (Meromorphic.const a₀)) z).pow n
  have hGm : Meromorphic G := fun z ↦ ((hLm.div (Meromorphic.const a₀)) z).pow n
  have hFnc := not_eventuallyEq_const_pow_div hf hfnc ha₀ hn1
  have hGnc := not_eventuallyEq_const_pow_div hLm hLnc ha₀ hn1
  have hinf_FG : SharesValueIM F G ⊤ :=
    (sharesValueIM_pow_div_top_iff hf hLm ha₀ hn1).mpr hinf_fL.to_IM
  obtain ⟨h1CM, hinfCM, α, β, γ, δ, hdet, hmob⟩ :=
    lemma2_11 hf hfnc k a q c hq hLnc ha₀ hn1 hinf_FG hH
  change SharesValueCM F G 1 at h1CM
  change SharesValueCM F G ⊤ at hinfCM
  change F =ᶠ[codiscrete ℂ] (fun z ↦ (α * G z + β) / (γ * G z + δ)) at hmob
  obtain ⟨CF0, _, hCF0⟩ := exists_const_truncatedLogCounting_coe_le_characteristic hf 0
  obtain ⟨CL0, _, hCL0⟩ := exists_const_truncatedLogCounting_coe_le_characteristic hLm 0
  by_cases hαγ : α ≠ 0 ∧ γ ≠ 0
  · exfalso
    obtain ⟨hα, hγ⟩ := hαγ
    have hb : α / γ ≠ 0 := div_ne_zero hα hγ
    have hzero_target : ∀ z : ℂ, valueMultiplicity F (α / γ) z = 0 := by
      intro z
      by_contra hnz
      have hpos : 0 < valueMultiplicity F (α / γ) z := Nat.pos_of_ne_zero hnz
      have hFt : valueMultiplicity F ⊤ z = 0 :=
        valueMultiplicity_eq_zero_of_ne hFm WithTop.coe_ne_top hpos
      have hGt : valueMultiplicity G ⊤ z = 0 := by
        rw [← (sharesValueCM_iff F G ⊤).mp hinfCM z]
        exact hFt
      have hGnn : (0 : WithTop ℤ) ≤ meromorphicOrderAt G z := by
        by_contra hlt
        push Not at hlt
        have hnt := meromorphicOrderAt_ne_top_of_not_const hGm hGnc z
        have hgt := valueMultiplicity_top G z
        rw [divisor_apply hGm.meromorphicOn (mem_univ z), hGt] at hgt
        lift meromorphicOrderAt G z to ℤ using hnt with d hd
        have hd_neg : d < 0 := WithTop.coe_lt_coe.mp hlt
        rw [WithTop.untop₀_coe] at hgt
        omega
      have hden_nn : (0 : WithTop ℤ) ≤ meromorphicOrderAt (fun w ↦ γ * G w + δ) z := by
        have hγG : (0 : WithTop ℤ) ≤ meromorphicOrderAt (fun w ↦ γ * G w) z := by
          have hmul : (fun w ↦ γ * G w) = (fun _ ↦ γ) * G := rfl
          rw [hmul, meromorphicOrderAt_mul (MeromorphicAt.const γ z) (hGm z)]
          exact add_nonneg analyticAt_const.meromorphicOrderAt_nonneg hGnn
        exact (le_min hγG analyticAt_const.meromorphicOrderAt_nonneg).trans
          (meromorphicOrderAt_add ((MeromorphicAt.const γ z).mul (hGm z))
            (MeromorphicAt.const δ z))
      have hden_mero : Meromorphic (fun w ↦ γ * G w + δ) :=
        ((Meromorphic.const γ).mul hGm).add (Meromorphic.const δ)
      have hden_ne : ¬ ((fun w ↦ γ * G w + δ) =ᶠ[codiscrete ℂ] 0) := fun h0 ↦ by
        have hex : ∀ᶠ w in 𝓝[≠] (0 : ℂ), γ * G w + δ ≠ 0 ∧ γ * G w + δ = 0 :=
          mem_codiscrete_iff_forall_mem_nhdsNE.mp
            ((codiscrete_linear_ne_zero hGm hGnc (u := γ) (v := δ) (Or.inl hγ)).and h0) 0
        obtain ⟨w, hw, hne0⟩ := hex.exists
        exact hw hne0
      have hden_nt : meromorphicOrderAt (fun w ↦ γ * G w + δ) z ≠ ⊤ := fun htop ↦
        hden_ne ((hden_mero.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩)
      have hsub_eq : (fun w ↦ F w - α / γ) =ᶠ[codiscrete ℂ]
          fun w ↦ (-(α * δ - β * γ) / γ) / (γ * G w + δ) := by
        filter_upwards [hmob,
          codiscrete_linear_ne_zero hGm hGnc (u := γ) (v := δ) (Or.inl hγ)] with w hw hdw
        have hFw : F w = (α * G w + β) / (γ * G w + δ) := hw
        rw [hFw, div_sub_div _ _ hdw hγ, div_div, mul_comm (γ * G w + δ) γ]
        congr 1
        ring
      have hFsub_m : Meromorphic (fun w ↦ F w - α / γ) := hFm.sub (Meromorphic.const (α / γ))
      have hFsub_ne : ¬ ((fun w ↦ F w - α / γ) =ᶠ[codiscrete ℂ] 0) := fun h0 ↦
        hFnc ⟨α / γ, h0.mono fun _ hw ↦ sub_eq_zero.mp hw⟩
      have hnum_ne : -(α * δ - β * γ) / γ ≠ 0 :=
        div_ne_zero (neg_ne_zero.mpr hdet) hγ
      have hord_pos : (0 : WithTop ℤ) < meromorphicOrderAt (fun w ↦ F w - α / γ) z := by
        have hdiv := valueMultiplicity_coe F (α / γ) z
        rw [divisor_apply hFsub_m.meromorphicOn (mem_univ z)] at hdiv
        have hnt : meromorphicOrderAt (fun w ↦ F w - α / γ) z ≠ ⊤ := fun htop ↦
          hFsub_ne ((hFsub_m.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩)
        lift meromorphicOrderAt (fun w ↦ F w - α / γ) z to ℤ using hnt with d hd
        rw [WithTop.untop₀_coe] at hdiv
        exact WithTop.coe_lt_coe.mpr (by omega)
      have hord_neg : meromorphicOrderAt (fun w ↦ F w - α / γ) z ≤ 0 := by
        have hmul_eq : (fun w ↦ (-(α * δ - β * γ) / γ) / (γ * G w + δ)) =
            (fun _ ↦ -(α * δ - β * γ) / γ) * (fun w ↦ γ * G w + δ)⁻¹ := by
          ext w; exact div_eq_mul_inv _ _
        rw [meromorphicOrderAt_congr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hsub_eq z),
          hmul_eq, meromorphicOrderAt_mul (MeromorphicAt.const _ z) (hden_mero z).inv,
          meromorphicOrderAt_inv, meromorphicOrderAt_const_ne_zero hnum_ne z, zero_add]
        lift meromorphicOrderAt (fun w ↦ γ * G w + δ) z to ℤ using hden_nt with d hd
        rw [← WithTop.LinearOrderedAddCommGroup.coe_neg]
        exact WithTop.coe_le_coe.mpr (by have : 0 ≤ d := WithTop.coe_le_coe.mp hden_nn; omega)
      exact not_le_of_gt hord_pos hord_neg
    refine contra_of_pow_div_two_targets hf hfnc ha₀ hn1 hb (by norm_cast; omega : (2 : ℝ) < n)
      (IsLogSmallError.of_const_of_not_const hf hfnc CF0) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    change truncatedLogCounting F ⊤ r + truncatedLogCounting F 0 r +
        truncatedLogCounting F (α / γ) r ≤
      2 * characteristic f ⊤ r + CF0
    rw [truncatedLogCounting_eq_zero_of_valueMultiplicity_zero hzero_target r,
      truncatedLogCounting_pow_div_top hf ha₀ hn1,
      truncatedLogCounting_pow_div_zero hf ha₀ hn1]
    have htop := truncatedLogCounting_top_le_characteristic (f := f) hr1
    have h0 := hCF0 r hr1
    rw [WithTop.coe_zero] at h0
    linarith
  · have hαγ_zero : α = 0 ∨ γ = 0 := by
      by_contra hnot
      push Not at hnot
      exact hαγ hnot
    rcases hαγ_zero with rfl | rfl
    · have hβ : β ≠ 0 := by
        intro h0; subst h0; simp at hdet
      have hγ : γ ≠ 0 := by
        intro h0; subst h0; simp at hdet
      let C : ℂ := γ / β
      let D : ℂ := δ / β
      have hC : C ≠ 0 := div_ne_zero hγ hβ
      have hFG_prod : ∀ᶠ w in codiscrete ℂ, F w * (C * G w + D) = 1 := by
        filter_upwards [hmob,
          codiscrete_linear_ne_zero hGm hGnc (u := γ) (v := δ) (Or.inl hγ)] with w hw hdw
        have hFw : F w = (0 * G w + β) / (γ * G w + δ) := hw
        rw [hFw]
        dsimp only [C, D]
        rw [zero_mul, zero_add]
        field_simp [hβ, hdw]
      have hGF_eq : G =ᶠ[codiscrete ℂ] fun w ↦ C⁻¹ * ((F w)⁻¹ - D) := by
        filter_upwards [hFG_prod, codiscrete_ne_zero_of_not_const hFm hFnc] with w hw hFw
        field_simp [hC, hFw]
        linear_combination hw
      obtain ⟨C₁, _, hle_GF⟩ :=
        characteristic_le_of_codiscrete_inv_linear hFm hGF_eq
      obtain ⟨C', _, hle_Lf⟩ :=
        characteristic_sub_le_characteristic_of_pow_div hf hLm ha₀ hn1 hle_GF
      by_cases h1pt : ∃ z₀ : ℂ, 0 < valueMultiplicity F 1 z₀
      · obtain ⟨z₀, hz₀⟩ := h1pt
        have hz₀G : 0 < valueMultiplicity G 1 z₀ := by
          rw [← (sharesValueCM_iff F G 1).mp h1CM z₀]
          exact hz₀
        have hFt := tendsto_nhdsNE_of_valueMultiplicity_pos hFm hFnc hz₀
        have hGt := tendsto_nhdsNE_of_valueMultiplicity_pos hGm hGnc hz₀G
        have hlim1 : Tendsto (fun w ↦ F w * (C * G w + D)) (𝓝[≠] z₀) (𝓝 (1 * (C * 1 + D))) :=
          hFt.mul (((tendsto_const_nhds.mul hGt).add tendsto_const_nhds))
        have hnhds_prod : ∀ᶠ w in 𝓝[≠] z₀, F w * (C * G w + D) = 1 :=
          mem_codiscrete_iff_forall_mem_nhdsNE.mp hFG_prod z₀
        have hlim2 : Tendsto (fun w ↦ F w * (C * G w + D)) (𝓝[≠] z₀) (𝓝 1) :=
          tendsto_const_nhds.congr' (hnhds_prod.mono fun _ h ↦ h.symm)
        have hCD : 1 * (C * 1 + D) = 1 := tendsto_nhds_unique hlim1 hlim2
        have hD : D = 1 - C := by linear_combination hCD
        by_cases hC1 : C = 1
        · exfalso
          have hFG1 : F * G =ᶠ[codiscrete ℂ] (1 : ℂ → ℂ) :=
            hFG_prod.mono fun w hw ↦ by
              simp only [Pi.mul_apply, Pi.one_apply]
              have h1w : C * G w + D = G w := by rw [hD, hC1]; ring
              rwa [h1w] at hw
          have hdiv_zero : divisor f univ = 0 := by
            ext z
            have hnt_f := meromorphicOrderAt_ne_top_of_not_const hf hfnc z
            have hnt_L := meromorphicOrderAt_ne_top_of_not_const hLm hLnc z
            lift meromorphicOrderAt f z to ℤ using hnt_f with mf hmf
            lift meromorphicOrderAt L z to ℤ using hnt_L with mL hmL
            have hainv_ord := meromorphicOrderAt_const_ne_zero (inv_ne_zero ha₀) z
            have hF_ord : meromorphicOrderAt F z = ((n : ℤ) * mf : ℤ) := by
              have hF_eq : F = (f * fun _ ↦ a₀⁻¹) ^ n := by
                ext w; simp [F, div_eq_mul_inv]
              rw [hF_eq, meromorphicOrderAt_pow ((hf z).mul (MeromorphicAt.const a₀⁻¹ z)),
                meromorphicOrderAt_mul (hf z) (MeromorphicAt.const a₀⁻¹ z), hainv_ord, add_zero,
                ← hmf]
              rfl
            have hG_ord : meromorphicOrderAt G z = ((n : ℤ) * mL : ℤ) := by
              have hG_eq : G = (L * fun _ ↦ a₀⁻¹) ^ n := by
                ext w; simp [G, div_eq_mul_inv]
              rw [hG_eq, meromorphicOrderAt_pow ((hLm z).mul (MeromorphicAt.const a₀⁻¹ z)),
                meromorphicOrderAt_mul (hLm z) (MeromorphicAt.const a₀⁻¹ z), hainv_ord, add_zero,
                ← hmL]
              rfl
            have hFG_ord : meromorphicOrderAt (F * G) z = 0 := by
              rw [meromorphicOrderAt_congr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hFG1 z)]
              exact meromorphicOrderAt_const_ne_zero one_ne_zero z
            rw [meromorphicOrderAt_mul (hFm z) (hGm z), hF_ord, hG_ord] at hFG_ord
            have hsum_ord : ((n : ℤ) * mf + (n : ℤ) * mL : ℤ) = 0 :=
              WithTop.coe_injective (by simpa [WithTop.coe_add] using hFG_ord)
            have hmL_eq : mL = -mf := by
              have hmul : (n : ℤ) * (mf + mL) = 0 := by linear_combination hsum_ord
              have hn0 : (n : ℤ) ≠ 0 := by omega
              have hadd0 := (mul_eq_zero.mp hmul).resolve_left hn0
              omega
            have hIM := (sharesValueIM_iff f L ⊤).mp hinf_fL.to_IM z
            have hvf : valueMultiplicity f ⊤ z = (-mf).toNat := by
              rw [valueMultiplicity_top, divisor_apply hf.meromorphicOn (mem_univ z), ← hmf,
                WithTop.untop₀_coe]
            have hvL : valueMultiplicity L ⊤ z = (-mL).toNat := by
              rw [valueMultiplicity_top, divisor_apply hLm.meromorphicOn (mem_univ z), ← hmL,
                WithTop.untop₀_coe]
            rw [hvf, hvL, hmL_eq, neg_neg] at hIM
            have hmf0 : mf = 0 := by omega
            rw [divisor_apply hf.meromorphicOn (mem_univ z), ← hmf, WithTop.untop₀_coe, hmf0]
            rfl
          obtain ⟨w, hw⟩ :=
            exists_eventuallyEq_const_of_order_zero_divisor_eq_zero hf hord hdiv_zero
          exact hfnc ⟨w, hw⟩
        · exfalso
          let b : ℂ := (1 - C)⁻¹
          have h1C : 1 - C ≠ 0 := sub_ne_zero.mpr (Ne.symm hC1)
          have hb : b ≠ 0 := inv_ne_zero h1C
          have hrel : (fun w ↦ F w - b) =ᶠ[codiscrete ℂ] fun w ↦ -(b * C) * F w * G w := by
            filter_upwards [hFG_prod] with w hw
            have hb_mul : b * (1 - C) = 1 := inv_mul_cancel₀ h1C
            calc F w - b = (F w * (1 - C) - 1) * b := by
                  have : (F w * (1 - C) - 1) * b = F w * (b * (1 - C)) - b := by ring
                  rw [this, hb_mul, mul_one]
              _ = (F w * (1 - C) - F w * (C * G w + D)) * b := by rw [hw]
              _ = -(b * C) * F w * G w := by rw [hD]; ring
          have hmult_le : ∀ z : ℂ, valueMultiplicity F b z ≤ valueMultiplicity G 0 z := by
            intro z
            by_cases hbz : valueMultiplicity F b z = 0
            · rw [hbz]; exact Nat.zero_le _
            · have hpos : 0 < valueMultiplicity F b z := Nat.pos_of_ne_zero hbz
              have hFtop : valueMultiplicity F ⊤ z = 0 :=
                valueMultiplicity_eq_zero_of_ne hFm WithTop.coe_ne_top hpos
              have hF0 : valueMultiplicity F 0 z = 0 :=
                valueMultiplicity_eq_zero_of_ne hFm (WithTop.coe_injective.ne hb) hpos
              have hFord0 := meromorphicOrderAt_eq_zero_of_valueMultiplicity_zero hFm hFnc hF0 hFtop
              have hcoeff : -(b * C) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hb hC)
              have hFb_ord : meromorphicOrderAt (fun w ↦ F w - b) z = meromorphicOrderAt G z := by
                rw [meromorphicOrderAt_congr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hrel z)]
                have hprod_eq : (fun w ↦ -(b * C) * F w * G w) =
                    ((fun _ ↦ -(b * C)) * F) * G := by ext w; simp [mul_assoc]
                rw [hprod_eq,
                  meromorphicOrderAt_mul ((MeromorphicAt.const _ z).mul (hFm z)) (hGm z),
                  meromorphicOrderAt_mul (MeromorphicAt.const _ z) (hFm z),
                  meromorphicOrderAt_const_ne_zero hcoeff z, hFord0, zero_add, zero_add]
              have hFsub_m : Meromorphic (fun w ↦ F w - b) := hFm.sub (Meromorphic.const b)
              rw [valueMultiplicity_coe, valueMultiplicity_zero,
                divisor_apply hFsub_m.meromorphicOn (mem_univ z),
                divisor_apply hGm.meromorphicOn (mem_univ z), hFb_ord]
          refine contra_of_pow_div_two_targets hf hfnc ha₀ hn1 hb
            (by norm_cast; omega : (3 : ℝ) < n)
            (IsLogSmallError.of_const_of_not_const hf hfnc (CF0 + C' + CL0)) ?_
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
          have hFb_le := truncatedLogCounting_le_of_valueMultiplicity_le hmult_le hr1
          change truncatedLogCounting F ⊤ r + truncatedLogCounting F 0 r +
              truncatedLogCounting F b r ≤
            3 * characteristic f ⊤ r + (CF0 + C' + CL0)
          dsimp only [F, G] at hFb_le ⊢
          rw [truncatedLogCounting_pow_div_zero hLm ha₀ hn1] at hFb_le
          rw [truncatedLogCounting_pow_div_top hf ha₀ hn1,
            truncatedLogCounting_pow_div_zero hf ha₀ hn1]
          have htop := truncatedLogCounting_top_le_characteristic (f := f) hr1
          have hF0 := hCF0 r hr1
          have hL0 := hCL0 r hr1
          rw [WithTop.coe_zero] at hF0 hL0
          have hLf := hle_Lf r hr1
          linarith
      · exfalso
        push Not at h1pt
        have hF1_zero : ∀ z : ℂ, valueMultiplicity F 1 z = 0 := fun z ↦
          Nat.eq_zero_of_le_zero (h1pt z)
        refine contra_of_pow_div_two_targets hf hfnc ha₀ hn1 one_ne_zero
          (by norm_cast; omega : (2 : ℝ) < n)
          (IsLogSmallError.of_const_of_not_const hf hfnc CF0) ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
        change truncatedLogCounting F ⊤ r + truncatedLogCounting F 0 r +
            truncatedLogCounting F (↑(1 : ℂ)) r ≤
          2 * characteristic f ⊤ r + CF0
        rw [WithTop.coe_one, truncatedLogCounting_eq_zero_of_valueMultiplicity_zero hF1_zero r,
          truncatedLogCounting_pow_div_top hf ha₀ hn1,
          truncatedLogCounting_pow_div_zero hf ha₀ hn1]
        have htop := truncatedLogCounting_top_le_characteristic (f := f) hr1
        have h0 := hCF0 r hr1
        rw [WithTop.coe_zero] at h0
        linarith
    · have hα : α ≠ 0 := by
        intro h0; subst h0; simp at hdet
      have hδ : δ ≠ 0 := by
        intro h0; subst h0; simp at hdet
      let A : ℂ := α / δ
      let B : ℂ := β / δ
      have hA : A ≠ 0 := div_ne_zero hα hδ
      have hFG_lin : F =ᶠ[codiscrete ℂ] fun w ↦ A * G w + B :=
        hmob.mono fun w hw ↦ by
          have hFw : F w = (α * G w + β) / (0 * G w + δ) := hw
          rw [hFw]
          dsimp only [A, B]
          simp only [zero_mul, zero_add]
          ring
      have hGF_lin : G =ᶠ[codiscrete ℂ] fun w ↦ A⁻¹ * (F w - B) :=
        hFG_lin.mono fun w hw ↦ by
          have hFw : F w = A * G w + B := hw
          dsimp only
          rw [hFw]
          field_simp [hA]
          ring
      obtain ⟨C₁, _, hle_GF⟩ :=
        characteristic_le_of_codiscrete_linear hFm hGF_lin
      obtain ⟨C', _, hle_Lf⟩ :=
        characteristic_sub_le_characteristic_of_pow_div hf hLm ha₀ hn1 hle_GF
      by_cases h1pt : ∃ z₀ : ℂ, 0 < valueMultiplicity F 1 z₀
      · obtain ⟨z₀, hz₀⟩ := h1pt
        have hz₀G : 0 < valueMultiplicity G 1 z₀ := by
          rw [← (sharesValueCM_iff F G 1).mp h1CM z₀]
          exact hz₀
        have hFt := tendsto_nhdsNE_of_valueMultiplicity_pos hFm hFnc hz₀
        have hGt := tendsto_nhdsNE_of_valueMultiplicity_pos hGm hGnc hz₀G
        have hlim1 : Tendsto (fun w ↦ A * G w + B) (𝓝[≠] z₀) (𝓝 (A * 1 + B)) :=
          (tendsto_const_nhds.mul hGt).add tendsto_const_nhds
        have hlim2 : Tendsto (fun w ↦ A * G w + B) (𝓝[≠] z₀) (𝓝 1) :=
          hFt.congr' (mem_codiscrete_iff_forall_mem_nhdsNE.mp hFG_lin z₀)
        have hAB : A * 1 + B = 1 := tendsto_nhds_unique hlim1 hlim2
        have hB : B = 1 - A := by linear_combination hAB
        by_cases hA1 : A = 1
        · filter_upwards [hFG_lin] with w hw
          change F w = G w
          have hFw : F w = A * G w + B := hw
          rw [hFw, hB, hA1]
          ring
        · exfalso
          have h1A : 1 - A ≠ 0 := sub_ne_zero.mpr (Ne.symm hA1)
          have hrel : (fun w ↦ F w - (1 - A)) =ᶠ[codiscrete ℂ] fun w ↦ A * G w :=
            hFG_lin.mono fun w hw ↦ by
              have hFw : F w = A * G w + B := hw
              dsimp only
              rw [hFw, hB]
              ring
          have hmult_eq : ∀ z : ℂ,
              valueMultiplicity F ((1 - A : ℂ) : WithTop ℂ) z = valueMultiplicity G 0 z := by
            intro z
            have hFsub_m : Meromorphic (fun w ↦ F w - (1 - A)) :=
              hFm.sub (Meromorphic.const (1 - A))
            have hord_eq : meromorphicOrderAt (fun w ↦ F w - (1 - A)) z =
                meromorphicOrderAt G z := by
              rw [meromorphicOrderAt_congr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hrel z)]
              have hmul : (fun w ↦ A * G w) = (fun _ ↦ A) * G := rfl
              rw [hmul, meromorphicOrderAt_mul (MeromorphicAt.const A z) (hGm z),
                meromorphicOrderAt_const_ne_zero hA z, zero_add]
            rw [valueMultiplicity_coe, valueMultiplicity_zero,
              divisor_apply hFsub_m.meromorphicOn (mem_univ z),
              divisor_apply hGm.meromorphicOn (mem_univ z), hord_eq]
          refine contra_of_pow_div_two_targets hf hfnc ha₀ hn1 h1A
            (by norm_cast; omega : (3 : ℝ) < n)
            (IsLogSmallError.of_const_of_not_const hf hfnc (CF0 + C' + CL0)) ?_
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
          have hF_eq :
              truncatedLogCounting F ((1 - A : ℂ) : WithTop ℂ) r = truncatedLogCounting G 0 r :=
            le_antisymm
              (truncatedLogCounting_le_of_valueMultiplicity_le (fun z ↦ (hmult_eq z).le) hr1)
              (truncatedLogCounting_le_of_valueMultiplicity_le (fun z ↦ (hmult_eq z).ge) hr1)
          change truncatedLogCounting F ⊤ r + truncatedLogCounting F 0 r +
              truncatedLogCounting F ((1 - A : ℂ) : WithTop ℂ) r ≤
            3 * characteristic f ⊤ r + (CF0 + C' + CL0)
          rw [hF_eq]
          dsimp only [F, G]
          rw [truncatedLogCounting_pow_div_top hf ha₀ hn1,
            truncatedLogCounting_pow_div_zero hf ha₀ hn1,
            truncatedLogCounting_pow_div_zero hLm ha₀ hn1]
          have htop := truncatedLogCounting_top_le_characteristic (f := f) hr1
          have hF0 := hCF0 r hr1
          have hL0 := hCL0 r hr1
          rw [WithTop.coe_zero] at hF0 hL0
          have hLf := hle_Lf r hr1
          linarith
      · exfalso
        push Not at h1pt
        have hF1_zero : ∀ z : ℂ, valueMultiplicity F 1 z = 0 := fun z ↦
          Nat.eq_zero_of_le_zero (h1pt z)
        refine contra_of_pow_div_two_targets hf hfnc ha₀ hn1 one_ne_zero
          (by norm_cast; omega : (2 : ℝ) < n)
          (IsLogSmallError.of_const_of_not_const hf hfnc CF0) ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
        change truncatedLogCounting F ⊤ r + truncatedLogCounting F 0 r +
            truncatedLogCounting F (↑(1 : ℂ)) r ≤
          2 * characteristic f ⊤ r + CF0
        rw [WithTop.coe_one, truncatedLogCounting_eq_zero_of_valueMultiplicity_zero hF1_zero r,
          truncatedLogCounting_pow_div_top hf ha₀ hn1,
          truncatedLogCounting_pow_div_zero hf ha₀ hn1]
        have htop := truncatedLogCounting_top_le_characteristic (f := f) hr1
        have h0 := hCF0 r hr1
        rw [WithTop.coe_zero] at h0
        linarith

end Case2

/-! ### Public Connectedness Extraction and Unified Uniqueness Engine -/

section PublicCore

/-- If two meromorphic functions `g, h : ℂ → ℂ` with non-constant `g` satisfy
`(fun z ↦ g z ^ n) =ᶠ[codiscrete ℂ] fun z ↦ h z ^ n` for `1 ≤ n`, then there exists an `n`-th
root of unity `t : ℂ` (`t ^ n = 1`) such that `g =ᶠ[codiscrete ℂ] fun z ↦ t * h z`. -/
theorem codiscrete_pow_eq_imp_const_mul {g h : ℂ → ℂ} (hg : Meromorphic g) (hh : Meromorphic h)
    (hgnc : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w) {n : ℕ} (hn : 1 ≤ n)
    (hpow : (fun z ↦ g z ^ n) =ᶠ[codiscrete ℂ] fun z ↦ h z ^ n) :
    ∃ t : ℂ, t ^ n = 1 ∧ g =ᶠ[codiscrete ℂ] fun z ↦ t * h z := by
  have hg_ne0 := codiscrete_ne_zero_of_not_const hg hgnc
  have hh_ne0 : ∀ᶠ z in codiscrete ℂ, h z ≠ 0 := by
    filter_upwards [hg_ne0, hpow] with z hgz hzw hh0
    apply hgz
    have hgn : g z ^ n = 0 := by rw [hzw, hh0, zero_pow (by omega)]
    exact eq_zero_of_pow_eq_zero hgn
  let q : ℂ → ℂ := fun z ↦ g z / h z
  have hqm : Meromorphic q := hg.div hh
  have hqpow1 : (fun z ↦ q z ^ n) =ᶠ[codiscrete ℂ] fun _ ↦ (1 : ℂ) := by
    filter_upwards [hpow, hh_ne0] with z hzw hhz
    dsimp only [q]
    rw [div_pow, hzw, div_self (pow_ne_zero n hhz)]
  have hq_ne0 : ¬ (q =ᶠ[codiscrete ℂ] 0) := fun h0 ↦ by
    have h01 : ∀ᶠ x in 𝓝[≠] (0 : ℂ), q x ^ n = 1 ∧ q x = 0 :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mp (hqpow1.and h0) 0
    obtain ⟨z, hz1, hz0⟩ := h01.exists
    have h10 : (1 : ℂ) = 0 := by
      calc (1 : ℂ) = q z ^ n := hz1.symm
        _ = 0 ^ n := by rw [hz0]
        _ = 0 := zero_pow (by omega)
    exact one_ne_zero h10
  have hq_ord0 : ∀ z : ℂ, meromorphicOrderAt q z = 0 := by
    intro z
    have hnt : meromorphicOrderAt q z ≠ ⊤ := fun htop ↦
      hq_ne0 ((hqm.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩)
    lift meromorphicOrderAt q z to ℤ using hnt with m hm
    have hpow_ord : meromorphicOrderAt (fun w ↦ q w ^ n) z = 0 := by
      rw [meromorphicOrderAt_congr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hqpow1 z)]
      exact meromorphicOrderAt_const_ne_zero one_ne_zero z
    have hqn : meromorphicOrderAt (fun w ↦ q w ^ n) z = ((n : ℤ) * m : ℤ) := by
      have hp : (fun w ↦ q w ^ n) = q ^ n := rfl
      rw [hp, meromorphicOrderAt_pow (hqm z), ← hm]
      rfl
    rw [hqn] at hpow_ord
    have hmul0 : (n : ℤ) * m = 0 := WithTop.coe_injective hpow_ord
    have hm0 : m = 0 := (mul_eq_zero.mp hmul0).resolve_left (by omega)
    subst hm0
    exact WithTop.coe_zero
  let q₀ : ℂ → ℂ := toMeromorphicNFOn q univ
  have hq₀_nf : MeromorphicNFOn q₀ univ := meromorphicNFOn_toMeromorphicNFOn q univ
  have hqq₀ : q =ᶠ[codiscrete ℂ] q₀ := toMeromorphicNFOn_eqOn_codiscrete hqm.meromorphicOn
  have hq₀_an : ∀ z : ℂ, AnalyticAt ℂ q₀ z := fun z ↦ by
    rw [← (hq₀_nf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt,
      meromorphicOrderAt_toMeromorphicNFOn hqm.meromorphicOn (mem_univ z), hq_ord0 z]
  have hq₀_diff : Differentiable ℂ q₀ := fun z ↦ (hq₀_an z).differentiableAt
  have hq₀_pow1 : ∀ z : ℂ, q₀ z ^ n = 1 := fun z ↦ by
    have hcont : ContinuousAt (fun w ↦ q₀ w ^ n) z :=
      ((hq₀_diff z).continuousAt).pow n
    have hnhds : (fun w ↦ q₀ w ^ n) =ᶠ[𝓝[≠] z] fun _ ↦ (1 : ℂ) := by
      have h1 : q₀ =ᶠ[codiscrete ℂ] q := hqq₀.symm
      filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.mp h1 z,
        mem_codiscrete_iff_forall_mem_nhdsNE.mp hqpow1 z] with w hw1 hw2
      rw [hw1]
      exact hw2
    have ht1 : Tendsto (fun w ↦ q₀ w ^ n) (𝓝[≠] z) (𝓝 (q₀ z ^ n)) :=
      hcont.continuousWithinAt.tendsto
    have ht2 : Tendsto (fun w ↦ q₀ w ^ n) (𝓝[≠] z) (𝓝 (1 : ℂ)) :=
      tendsto_const_nhds.congr' hnhds.symm
    exact tendsto_nhds_unique ht1 ht2
  have hq₀_deriv0 : ∀ z : ℂ, deriv q₀ z = 0 := fun z ↦ by
    have hd1 : HasDerivAt (fun w ↦ q₀ w ^ n) ((n : ℂ) * q₀ z ^ (n - 1) * deriv q₀ z) z :=
      (hq₀_diff z).hasDerivAt.fun_pow n
    have hfn_eq : (fun w ↦ q₀ w ^ n) = fun _ ↦ (1 : ℂ) := funext hq₀_pow1
    have hd2 : HasDerivAt (fun w ↦ q₀ w ^ n) 0 z := by
      rw [hfn_eq]
      exact hasDerivAt_const z (1 : ℂ)
    have heq := hd1.unique hd2
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq₀_ne : q₀ z ≠ 0 := fun hz ↦ by
      have := hq₀_pow1 z
      rw [hz, zero_pow (by omega)] at this
      exact zero_ne_one this
    have hpow_ne : q₀ z ^ (n - 1) ≠ 0 := pow_ne_zero _ hq₀_ne
    exact (mul_eq_zero.mp heq).resolve_left (mul_ne_zero hn_ne hpow_ne)
  let t : ℂ := q₀ 0
  refine ⟨t, hq₀_pow1 0, ?_⟩
  filter_upwards [hqq₀, hh_ne0] with z hqz hhz
  have hconst : q₀ z = t := is_const_of_deriv_eq_zero hq₀_diff hq₀_deriv0 z 0
  dsimp only [q] at hqz
  exact (div_eq_iff hhz).mp (hqz.trans hconst)

/-- Unified weighted two-set uniqueness engine covering both Theorem 2.4 (`m = 1, 7 ≤ n`) and
Theorem 2.5 (`2 ≤ m, 6 ≤ n`): if non-constant zero-order meromorphic `f` and `L_k(f, Δ)` share
`(S₁, m)` and `(S₂, 0)` where `S₁ = rootSetTop a₀ n` (`a₀ ≠ 0`) and `S₂ = {⊤}`, then there
exists `t : ℂ` with `t ^ n = 1` and `L_k(f, Δ) =ᶠ[codiscrete ℂ] fun z ↦ t * f z`. -/
theorem uniqueness_of_sharesSet_weight {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    (k m n : ℕ) (hm_spec : (m = 1 ∧ 7 ≤ n) ∨ (2 ≤ m ∧ 6 ≤ n))
    (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0) {a₀ : ℂ} (ha₀ : a₀ ≠ 0)
    (hS1 : SharesSetWithWeight f (linearQDiff k a q c f) (rootSetTop a₀ n) (m : ℕ∞))
    (hS2 : SharesSetWithWeight f (linearQDiff k a q c f) inftySet 0) :
    ∃ t : ℂ, t ^ n = 1 ∧ linearQDiff k a q c f =ᶠ[codiscrete ℂ] fun z ↦ t * f z := by
  have hn6 : 6 ≤ n := by rcases hm_spec with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hLnc : ¬ ∃ w : ℂ, linearQDiff k a q c f =ᶠ[codiscrete ℂ] fun _ ↦ w :=
    not_const_linearQDiff_of_sharesSet hf hfnc (by omega) ha₀ hS1
  have hLm := meromorphic_linearQDiff hf k a q c hq
  have hpow : (fun z ↦ (f z / a₀) ^ n) =ᶠ[codiscrete ℂ]
      fun z ↦ (linearQDiff k a q c f z / a₀) ^ n := by
    by_cases hH :
        yiAuxH (fun z ↦ (f z / a₀) ^ n) (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n)
          =ᶠ[codiscrete ℂ] 0
    · have hinf_fL : SharesValueWithWeight f (linearQDiff k a q c f) ⊤ 0 :=
        (sharesSet_S2_iff f _ 0).mp hS2
      exact case2_contradiction_or_pow_eq hf hfnc hord k n hn6 a q c hq hLnc ha₀
        hinf_fL hH
    · exact absurd (case1_contradiction hf hfnc hord k m n hm_spec a q c hq hLnc ha₀ hS1 hS2 hH)
        False.elim
  have hpow' : (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) =ᶠ[codiscrete ℂ]
      fun z ↦ (f z / a₀) ^ n := hpow.symm
  obtain ⟨t, ht, hmul⟩ := codiscrete_pow_eq_imp_const_mul
    (hLm.div (Meromorphic.const a₀)) (hf.div (Meromorphic.const a₀))
    (fun ⟨w, hw⟩ ↦ hLnc ⟨w * a₀, hw.mono fun z hz ↦ by
      have : linearQDiff k a q c f z / a₀ = w := hz
      exact (div_eq_iff ha₀).mp this⟩) (by omega) hpow'
  refine ⟨t, ht, hmul.mono fun z hz ↦ ?_⟩
  have hdiv : linearQDiff k a q c f z / a₀ = t * (f z / a₀) := hz
  field_simp [ha₀] at hdiv
  exact hdiv

end PublicCore

end Papers.arxiv_2103_03630
